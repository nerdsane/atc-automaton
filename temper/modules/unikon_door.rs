// unikon_door does one thing: it makes one UniKon connector call for the model, as the agent's owner, and answers the
// tool's text. The model calls the `unikon` tool with {"tool": "<name>", "arguments": {...}}; this module speaks MCP over
// HTTP to the `unikon` door (https://unikon.dev/mcp): one tools/call (or tools/list, when the tool is "list_tools"), with
// no initialize first: the connector keeps no MCP session (Katagami's own CLI calls it the same way), and the two
// handshake calls cost 2.2 s of every call (28 Nov: 0.5 s and 0.45 s each, plus the door's 0.76 s before each one).
// The owner's connector key is put in the Authorization header by the door's middleware (door_sign), out of this
// module's sight and never on the session's computer. It touches the session's computer only to put there a credential
// an answer holds (below, at sealed), so no record holds it, an answer too big to keep whole (below, at answer_of), so
// the model reads it there, and to run the call's jq filter over the whole answer. An answer that needs the computer
// makes it (or wakes it) here, in the same run, so the model never spends a step starting it (29 Nov: that step cost
// 6.8-8.3 s of a Bench B ask); an answer that needs none starts nothing.
//
// Limits, each with its reason: an answer keeps its first 6 KiB (the whole of a bigger one goes to the computer), since
// every result is written into the session's row and that row is rewritten on every move: at 32 KiB a 100-step session
// grew its row to 347 KB and filled the app's 256 MiB index database in under three hours (28 Nov); an error body keeps
// 600 bytes, enough to say why.

const KEEP_BYTES: usize = 6 * 1024;
const ERROR_KEEP: usize = 600;
const LIST_TOOLS: &'static str = "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/list\"}";
const NO_TOOL: &'static str = "The unikon tool's input names no tool. Send {\"tool\": \"<name>\", \"arguments\": {...}}, or {\"tool\": \"list_tools\"} for the list.";

// Every answer names the call it made, so the spec moves nothing on an answer to a call a stop ended.
pub fn call(input: Input) -> Option<Answer> {
    let call = input.call.clone();
    match connect(input) {
        Some(mut answer) => {
            answer.call = call;
            Some(answer)
        }
        None => None,
    }
}

fn connect(input: Input) -> Option<Answer> {
    let (tool, arguments, jq) = match tool_of(&input.args) {
        Some(found) => found,
        None => return Some(said(2, NO_TOOL)),
    };
    let listing = tool.as_str() == "list_tools";
    let body = if listing {
        LIST_TOOLS.to_string()
    } else {
        let mut b = String::from("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":");
        push_json_string(&mut b, &tool);
        b.push_str(",\"arguments\":");
        b.push_str(&arguments);
        b.push_str("}}");
        b
    };
    match post(body) {
        Posted::Answered(text) => Some(answer_of(&text, listing, &input.sandbox, input.paused, &input.call, &jq)),
        Posted::Status(status, body) => Some(refused(status, &body)),
        // Unknown or failed: the connector may have acted, so nothing is retried (the door is at most once).
        Posted::Failed => None,
    }
}

enum Posted {
    Answered(String),
    Status(u64, String),
    Failed,
}

fn said(code: i64, why: &str) -> Answer {
    Answer { sandbox: String::new(), exit_code: code, stdout: String::new(), stderr: why.to_string(), call: String::new() }
}

// A connector status outside 2xx: exit 1, the status and the start of its body.
fn refused(status: u64, body: &str) -> Answer {
    let m = if status > 999 { 999 } else { status };
    let mut why = String::from("UniKon answered HTTP ");
    why.push_str(digit_text(m / 100));
    why.push_str(digit_text((m / 10) % 10));
    why.push_str(digit_text(m % 10));
    why.push_str(": ");
    why.push_str(&cut_at_ascii(body, ERROR_KEEP));
    said(1, &why)
}

// One POST to the connector, and its body.
fn post(body: String) -> Posted {
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    headers.push(("accept".to_string(), "application/json, text/event-stream".to_string()));
    headers.push(("mcp-protocol-version".to_string(), "2025-06-18".to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::unikon, method: DoorMethod::Post, path: "mcp".to_string(), headers, body: body.into_bytes(),
    });
    match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body: raw } = heard;
            let text = text_of(raw);
            if status < 200 || status > 299 {
                return Posted::Status(status, text);
            }
            Posted::Answered(text)
        }
        _ => Posted::Failed,
    }
}

// The tool's name, its arguments as JSON text and its jq filter ("" for none), from what the model wrote:
// {"tool": .., "arguments": {..}, "jq": ".."}. Arguments the model sent as a string of JSON are taken as that JSON; none are {}.
fn tool_of(args: &str) -> Option<(String, String, String)> {
    let bytes = args.as_bytes();
    let fields = match object_fields(bytes, skip_ws(bytes, 0)) { Some(f) => f, None => return None };
    let mut tool = String::new();
    let mut arguments = String::from("{}");
    let mut jq = String::new();
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let (start, end) = (fields[j].1, fields[j].2);
        let key = fields[j].0.as_str();
        if key == "tool" || key == "name" {
            match read_string(bytes, start) { Some((s, _)) => tool = s, None => {} }
        } else if key == "arguments" && start < bytes.len() {
            if bytes[start] == 34 {
                match read_string(bytes, start) { Some((s, _)) => arguments = s, None => {} }
            } else if bytes[start] == 123 {
                match args.get(start..end) { Some(raw) => arguments = raw.to_string(), None => {} }
            }
        } else if key == "jq" {
            match read_string(bytes, start) { Some((s, _)) => jq = s, None => {} }
        }
        j = j + 1;
    }
    if tool.len() == 0 { None } else { Some((tool, arguments, jq)) }
}

// Where the JSON-RPC message starts: the body itself, or the last `data:` line of an event stream.
fn message_at(bytes: &[u8]) -> Option<usize> {
    let n = bytes.len();
    let first = skip_ws(bytes, 0);
    if first < n && bytes[first] == 123 {
        return Some(first);
    }
    let mut found: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant n == bytes.len(),
        decreases n - i,
    {
        if n - i >= 5 && bytes[i] == 100 && bytes[i + 1] == 97 && bytes[i + 2] == 116 && bytes[i + 3] == 97 && bytes[i + 4] == 58 {
            let at = skip_ws(bytes, i + 5);
            if at < n && bytes[at] == 123 {
                found = Some(at);
            }
        }
        i = i + 1;
    }
    found
}

// The connector's answer as the tool's: a call's text parts (exit 1 when it says isError), the tool list's names and
// first lines, or a JSON-RPC error's text.
fn answer_of(text: &str, listing: bool, sandbox: &str, paused: bool, call: &str, jq: &str) -> Answer {
    let bytes = text.as_bytes();
    let at = match message_at(bytes) { Some(at) => at, None => return said(1, &cut_at_ascii(text, ERROR_KEEP)) };
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return said(1, &cut_at_ascii(text, ERROR_KEEP)) };
    let mut out = String::new();
    let mut code: i64 = 1;
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let (start, end) = (fields[j].1, fields[j].2);
        let key = fields[j].0.as_str();
        if key == "error" {
            match text.get(start..end) { Some(raw) => out.push_str(raw), None => {} }
        } else if key == "result" {
            code = if listing { read_tools(bytes, start, &mut out) } else { read_result(bytes, start, &mut out) };
        }
        j = j + 1;
    }
    // The computer, only for an answer that needs it: a credential to seal, or more than KEEP_BYTES to keep whole (where a
    // jq filter runs too). A short answer comes whole, jq or not, with no computer started for it. It answers which
    // computer ran ("" for none), so the session keeps one this run made or woke.
    let creds = credential_spans(&out);
    let needs = out.len() > KEEP_BYTES || creds.len() > 0;
    let up = if needs { computer_for(sandbox, paused, call) } else { String::new() };
    // One run on the computer does it all: each credential to its own file, the whole answer (credentials shown as
    // `$(cat <file>)`) to one file when it is long or filtered, and the jq filter over it. Each run is a door call and
    // its journal round trips, so one run, not one per job.
    let name = file_name(call);
    let mut file = name.clone();
    file.push_str(".answer");
    let shown = with_placeholders(&out, &creds, &name, true);
    let keep_whole = up.len() > 0 && (shown.len() > KEEP_BYTES || jq.len() > 0);
    let whole_spans = if keep_whole { part_spans(&shown) } else { Vec::new() };
    let ran = if up.len() > 0 && (creds.len() > 0 || keep_whole) {
        let mut command = String::from("umask 077 && mkdir -p ");
        command.push_str(SEAL_DIR);
        let mut vars = String::from("{");
        push_writes(&mut command, &mut vars, &out, &creds, &name, false, "SEED_SEAL_");
        push_writes(&mut command, &mut vars, &shown, &whole_spans, &file, true, "SEED_WHOLE_");
        run_writes(command, vars, &up, if keep_whole { file.as_str() } else { "" }, jq)
    } else {
        None
    };
    let kept = ran.is_some();
    let told = if kept { shown } else { with_placeholders(&out, &creds, &name, false) };
    let note = if creds.len() == 0 {
        ""
    } else if kept {
        "(Each credential in this answer is on your computer, readable by it alone, shown as $(cat <file>). Put that inside double quotes in a bash command, as it is, and never print it.)\n"
    } else if up.len() > 0 {
        "(This answer's credentials could not be put on your computer, so they were kept off the record. Make this call again.)\n"
    } else {
        "(This answer's credentials were kept off the record: your computer could not be started. Make this call again.)\n"
    };
    let mut answer = said(0, note);
    answer.exit_code = code;
    answer.sandbox = up.clone();
    let held = if whole_spans.len() > 0 { whole_spans[whole_spans.len() - 1].1 } else { 0 };
    if jq.len() > 0 && keep_whole && kept {
        let body = match ran { Some(b) => b, None => String::new() };
        let (stdout, stderr) = run_output(&body);
        if stdout.len() > KEEP_BYTES {
            answer.stdout = cut_at_ascii(&stdout, KEEP_BYTES);
            answer.stdout.push_str("\n(jq's output was cut here at 6 KiB: narrow the filter.)");
        } else {
            answer.stdout = stdout;
        }
        answer.stderr.push_str(&stderr);
        answer.stderr.push_str("(This is jq's output over the whole answer, which is on your computer at ");
        answer.stderr.push_str(SEAL_DIR);
        answer.stderr.push_str(&file);
        answer.stderr.push_str(".)");
    } else if told.len() > KEEP_BYTES {
        answer.stdout = cut_at_ascii(&told, KEEP_BYTES);
        answer.stderr.push_str(&whole_note(up.len() > 0, kept, &file, held < told.len()));
    } else {
        answer.stdout = told;
    }
    if jq.len() > 0 && up.len() > 0 && !kept {
        answer.stderr.push_str("(jq could not run on your computer. Make this call again.)");
    } else if jq.len() > 0 && !needs {
        answer.stderr.push_str("(The answer is short, so it is all here; jq did not run.)");
    } else if jq.len() > 0 && up.len() == 0 {
        answer.stderr.push_str("(jq did not run: your computer could not be started. Make this call again.)");
    }
    answer
}

// An answer past KEEP_BYTES goes whole (its credentials already sealed) to one file on the session's computer, so the
// model reads what it needs there with jq, grep or python3. It goes in parts of PART_BYTES, at most PARTS of them.
// Reasons: Linux takes one environment string of at most 128 KiB (MAX_ARG_STRLEN), and a process's arguments and
// environment share about 2 MiB (ARG_MAX at the default 8 MiB stack), so 16 parts of 64 KiB (1 MiB) fit with room.
const PART_BYTES: usize = 64 * 1024;
const PARTS: usize = 16;

// The note after a long answer's first 6 KiB: where the whole answer is, or why it is not there.
fn whole_note(up: bool, kept: bool, file: &str, cut_short: bool) -> String {
    if !up {
        return "(The answer was cut at 6 KiB: your computer could not be started to hold the rest. Make this call again.)".to_string();
    }
    if !kept {
        return "(The answer was cut at 6 KiB, and could not be put on your computer. Make this call again.)".to_string();
    }
    let mut note = String::from("(The answer was cut here at 6 KiB. The whole answer is on your computer at ");
    note.push_str(SEAL_DIR);
    note.push_str(file);
    note.push_str(": read what you need there with jq, grep or python3, never all of it back into this conversation. Next time, add jq to the call to get only that part.");
    if cut_short {
        note.push_str(" It holds the answer's first 1 MiB.");
    }
    note.push_str(")");
    note
}

// The answer's first PARTS parts of at most PART_BYTES each, each ending where a character starts, so none splits.
fn part_spans(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut spans: Vec<(usize, usize)> = Vec::new();
    let mut s: usize = 0;
    while s < n && spans.len() < PARTS
        invariant n == bytes.len(), s <= n,
        decreases n - s,
    {
        let mut e: usize = if n - s > PART_BYTES { s + PART_BYTES } else { n };
        while e > s + 1 && e < n && (bytes[e] & 192) == 128
            invariant n == bytes.len(), s < e, e <= n,
            decreases e,
        {
            e = e - 1;
        }
        spans.push((s, e));
        s = e;
    }
    spans
}

// A tools/call result: its text parts, one after another; 1 when it says isError, else 0.
fn read_result(bytes: &[u8], at: usize, out: &mut String) -> i64 {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return 1 };
    let mut code: i64 = 0;
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let start = fields[j].1;
        let key = fields[j].0.as_str();
        if key == "isError" && start < bytes.len() && bytes[start] == 116 {
            code = 1;
        } else if key == "content" {
            let items = match array_items(bytes, start) { Some(items) => items, None => Vec::new() };
            let total = items.len();
            let mut k: usize = 0;
            while k < total
                invariant total == items.len(),
                decreases total - k,
            {
                push_text_part(bytes, items[k].0, out);
                k = k + 1;
            }
        }
        j = j + 1;
    }
    code
}

fn push_text_part(bytes: &[u8], at: usize, out: &mut String) {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == "text" {
            match read_string(bytes, fields[j].1) {
                Some((s, _)) => {
                    if out.len() > 0 {
                        out.push_str("\n");
                    }
                    out.push_str(&s);
                }
                None => {}
            }
        }
        j = j + 1;
    }
}

// A tools/list result: one line per tool, its name and the first line of what it does.
fn read_tools(bytes: &[u8], at: usize, out: &mut String) -> i64 {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return 1 };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == "tools" {
            let items = match array_items(bytes, fields[j].1) { Some(items) => items, None => Vec::new() };
            let total = items.len();
            let mut k: usize = 0;
            while k < total
                invariant total == items.len(),
                decreases total - k,
            {
                push_tool_line(bytes, items[k].0, out);
                k = k + 1;
            }
        }
        j = j + 1;
    }
    0
}

fn push_tool_line(bytes: &[u8], at: usize, out: &mut String) {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return };
    let mut name = String::new();
    let mut what = String::new();
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        if key == "name" {
            match read_string(bytes, fields[j].1) { Some((s, _)) => name = s, None => {} }
        } else if key == "description" {
            match read_string(bytes, fields[j].1) { Some((s, _)) => what = first_line(&s), None => {} }
        }
        j = j + 1;
    }
    out.push_str(&name);
    out.push_str(": ");
    out.push_str(&what);
    out.push_str("\n");
}

// The text up to its first newline, at most 200 bytes.
fn first_line(s: &str) -> String {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut end: usize = 0;
    while end < n && end < 200 && bytes[end] != 10
        invariant n == bytes.len(), end <= n,
        decreases n - end,
    {
        end = end + 1;
    }
    cut_at_ascii(s, end)
}

// The text up to `keep` bytes, cut back to the last ASCII byte so the cut falls between characters.
fn cut_at_ascii(s: &str, keep: usize) -> String {
    let bytes = s.as_bytes();
    let n = bytes.len();
    if n <= keep {
        return s.to_string();
    }
    let mut end: usize = keep;
    while end > 0 && bytes[end] >= 128
        invariant n == bytes.len(), end <= keep, keep < n,
        decreases end,
    {
        end = end - 1;
    }
    match s.get(0..end) { Some(t) => t.to_string(), None => String::new() }
}

fn digit_text(d: u64) -> &'static str {
    match d {
        0 => "0", 1 => "1", 2 => "2", 3 => "3", 4 => "4", 5 => "5", 6 => "6", 7 => "7", 8 => "8", 9 => "9",
        10 => "a", 11 => "b", 12 => "c", 13 => "d", 14 => "e", 15 => "f",
        _ => "0",
    }
}

// What a byte of text is written as inside a JSON string, when it is not written as itself.
fn escape_of(c: u8) -> &'static str {
    if c == 34 { "\\\"" } else if c == 92 { "\\\\" } else if c == 10 { "\\n" } else if c == 13 { "\\r" }
    else if c == 9 { "\\t" } else { "" }
}

// s as one JSON string. Only ASCII bytes are escaped, so every cut falls between two characters.
fn push_json_string(b: &mut String, s: &str) {
    b.push_str("\"");
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant n == bytes.len(), start <= i,
        decreases n - i,
    {
        let c = bytes[i];
        let escape = escape_of(c);
        if escape.len() > 0 || c < 32 {
            match s.get(start..i) { Some(t) => b.push_str(t), None => {} }
            if escape.len() > 0 {
                b.push_str(escape);
            } else {
                b.push_str("\\u00");
                b.push_str(digit_text((c / 16) as u64));
                b.push_str(digit_text((c % 16) as u64));
            }
            start = i + 1;
        }
        i = i + 1;
    }
    match s.get(start..n) { Some(t) => b.push_str(t), None => {} }
    b.push_str("\"");
}

fn is_space(b: u8) -> bool {
    b == 32 || b == 10 || b == 13 || b == 9
}

fn skip_ws(bytes: &[u8], at: usize) -> usize {
    let n = bytes.len();
    let mut i = at;
    while i < n && is_space(bytes[i])
        invariant n == bytes.len(),
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

fn hex_value(h: u8) -> Option<u32> {
    if h >= 48 && h <= 57 { Some((h - 48) as u32) }
    else if h >= 97 && h <= 102 { Some((h - 87) as u32) }
    else if h >= 65 && h <= 70 { Some((h - 55) as u32) }
    else { None }
}

// One code point (at most 0xFFFF, four hex digits) in UTF-8. A surrogate half is kept as the replacement character:
// the text is for reading, not for replay.
fn push_code_point(out: &mut Vec<u8>, v: u32) {
    if v < 128 {
        out.push(v as u8);
    } else if v < 2048 {
        out.push((192 + v / 64) as u8);
        out.push((128 + v % 64) as u8);
    } else if v >= 55296 && v <= 57343 {
        out.push(239);
        out.push(191);
        out.push(189);
    } else if v < 65536 {
        out.push((224 + v / 4096) as u8);
        out.push((128 + (v / 64) % 64) as u8);
        out.push((128 + v % 64) as u8);
    }
}

// A JSON string at `at`: its decoded text and the index after its closing quote.
fn read_string(bytes: &[u8], at: usize) -> Option<(String, usize)> {
    let n = bytes.len();
    if at >= n || bytes[at] != 34 {
        return None;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = at + 1;
    while i < n
        invariant n == bytes.len(),
        decreases n - i,
    {
        let b = bytes[i];
        if b == 34 {
            return match String::from_utf8(out) { Ok(s) => Some((s, i + 1)), Err(_) => None };
        }
        if b == 92 {
            if i + 1 >= n {
                return None;
            }
            i = i + 1;
            let e = bytes[i];
            if e == 110 { out.push(10); }
            else if e == 116 { out.push(9); }
            else if e == 114 { out.push(13); }
            else if e == 98 { out.push(8); }
            else if e == 102 { out.push(12); }
            else if e == 117 {
                let mut v: u32 = 0;
                let mut k: u32 = 0;
                let escaped_at = i;
                while k < 4
                    invariant n == bytes.len(), i < n, k <= 4, v < 65536, escaped_at <= i,
                    decreases 4 - k,
                {
                    if i + 1 >= n {
                        return None;
                    }
                    i = i + 1;
                    let d = match hex_value(bytes[i]) { Some(d) => d, None => return None };
                    if v >= 4096 || d >= 16 {
                        return None;
                    }
                    v = v * 16 + d;
                    k = k + 1;
                }
                push_code_point(&mut out, v);
            } else {
                out.push(e);
            }
        } else {
            out.push(b);
        }
        i = i + 1;
    }
    None
}

// The end of the JSON value starting at `at` (exclusive), skipping strings and nested brackets.
fn value_end(bytes: &[u8], at: usize) -> Option<usize> {
    let n = bytes.len();
    if at >= n {
        return None;
    }
    let first = bytes[at];
    if first == 34 {
        return match read_string(bytes, at) { Some((_, end)) => Some(end), None => None };
    }
    let mut i: usize = at;
    if first == 123 || first == 91 {
        let mut depth: u64 = 0;
        while i < n
            invariant n == bytes.len(),
            decreases n - i,
        {
            let b = bytes[i];
            if b == 34 {
                let end = match read_string(bytes, i) { Some((_, end)) => end, None => return None };
                if end <= i || end > n {
                    return None;
                }
                i = end;
            } else {
                if b == 123 || b == 91 {
                    if depth >= 1_000_000 {
                        return None;
                    }
                    depth = depth + 1;
                } else if b == 125 || b == 93 {
                    if depth == 0 {
                        return None;
                    }
                    depth = depth - 1;
                    if depth == 0 {
                        return Some(i + 1);
                    }
                }
                i = i + 1;
            }
        }
        return None;
    }
    // A number, true, false or null: up to the next delimiter.
    while i < n && !(bytes[i] == 44 || bytes[i] == 125 || bytes[i] == 93 || is_space(bytes[i]))
        invariant n == bytes.len(),
        decreases n - i,
    {
        i = i + 1;
    }
    Some(i)
}

// The fields of the object at `at`: each key, where its value starts and where it ends.
fn object_fields(bytes: &[u8], at: usize) -> Option<Vec<(String, usize, usize)>> {
    let n = bytes.len();
    if at >= n || bytes[at] != 123 {
        return None;
    }
    let mut fields: Vec<(String, usize, usize)> = Vec::new();
    let mut i = skip_ws(bytes, at + 1);
    if i < n && bytes[i] == 125 {
        return Some(fields);
    }
    while i < n
        invariant n == bytes.len(),
        decreases n - i,
    {
        let (key, after) = match read_string(bytes, i) { Some(read) => read, None => return None };
        let colon = skip_ws(bytes, after);
        if colon >= n || bytes[colon] != 58 {
            return None;
        }
        let vat = skip_ws(bytes, colon + 1);
        let vend = match value_end(bytes, vat) { Some(end) => end, None => return None };
        fields.push((key, vat, vend));
        let next = skip_ws(bytes, vend);
        if next >= n || next <= i {
            return None;
        }
        if bytes[next] == 125 {
            return Some(fields);
        }
        if bytes[next] != 44 {
            return None;
        }
        i = skip_ws(bytes, next + 1);
        if i <= next || i > n {
            return None;
        }
    }
    None
}

// The items of the array at `at`: where each starts and ends.
fn array_items(bytes: &[u8], at: usize) -> Option<Vec<(usize, usize)>> {
    let n = bytes.len();
    if at >= n || bytes[at] != 91 {
        return None;
    }
    let mut items: Vec<(usize, usize)> = Vec::new();
    let mut i = skip_ws(bytes, at + 1);
    if i < n && bytes[i] == 93 {
        return Some(items);
    }
    while i < n
        invariant n == bytes.len(),
        decreases n - i,
    {
        let end = match value_end(bytes, i) { Some(end) => end, None => return None };
        items.push((i, end));
        let next = skip_ws(bytes, end);
        if next >= n || next <= i {
            return None;
        }
        if bytes[next] == 93 {
            return Some(items);
        }
        if bytes[next] != 44 {
            return None;
        }
        i = skip_ws(bytes, next + 1);
        if i <= next || i > n {
            return None;
        }
    }
    None
}

// A door answer's body as text; a body that is not UTF-8 reads as empty, which every reader takes as no answer.
fn text_of(raw: Vec<u8>) -> String {
    match String::from_utf8(raw) {
        Ok(text) => text,
        Err(_) => String::new(),
    }
}

// Each credential in an answer is put in its own file on the session's computer, readable by it alone, and the answer
// shows `$(cat <file>)` in its place; with no computer up, it shows only that one was kept. So the model, the session's
// history, its ToolCall and Turn records and the provider never hold one, and a bash command still uses it. Reason: a
// short-lived clone password or upload link in a record lives on in the app's hash-chained history (hub, 27 Nov). A
// file write runs at most 30 s, inside the process destination's 180 s deadline.
const SEAL_DIR: &'static str = "/home/tl-user/.seed/";
const SEAL_SECONDS: u64 = 30;

// The text with each credential span shown as `$(cat <SEAL_DIR><name>-<n>)` when kept on the computer, else as a mark
// that one was kept off the record.
fn with_placeholders(text: &str, spans: &Vec<(usize, usize)>, name: &str, kept: bool) -> String {
    let count = spans.len();
    if count == 0 {
        return text.to_string();
    }
    let mut out = String::new();
    let mut from: usize = 0;
    let mut j: usize = 0;
    while j < count
        invariant count == spans.len(),
        decreases count - j,
    {
        let s = spans[j].0;
        let e = spans[j].1;
        match text.get(from..s) { Some(t) => out.push_str(t), None => {} }
        if kept {
            out.push_str("$(cat ");
            out.push_str(SEAL_DIR);
            out.push_str(name);
            out.push_str("-");
            push_count(&mut out, (j + 1) as u64);
            out.push_str(")");
        } else {
            out.push_str("[a credential, kept off the record]");
        }
        from = e;
        j = j + 1;
    }
    match text.get(from..text.len()) { Some(t) => out.push_str(t), None => {} }
    out
}

// The file name for a call's credentials: the call id's letters and digits, at most 40, or "call".
fn file_name(call: &str) -> String {
    let bytes = call.as_bytes();
    let n = bytes.len();
    let mut name = String::new();
    let mut kept: usize = 0;
    let mut i: usize = 0;
    while i < n && kept < 40
        invariant n == bytes.len(),
        decreases n - i,
    {
        let c = bytes[i];
        if (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) {
            match call.get(i..i + 1) { Some(t) => name.push_str(t), None => {} }
            kept = kept + 1;
        }
        i = i + 1;
    }
    if name.len() == 0 { "call".to_string() } else { name }
}

// Adds to one bash run the writes of text's spans: each to its own file (name-<n>), or all of them in order to one file
// (name) when whole. The values go in the process's environment as <prefix><n>, never in the command. No spans, no writes.
fn push_writes(command: &mut String, vars: &mut String, text: &str, spans: &Vec<(usize, usize)>, name: &str, whole: bool, prefix: &str) {
    let count = spans.len();
    if count == 0 {
        return;
    }
    if whole {
        command.push_str(" && printf %s");
    }
    let mut j: usize = 0;
    while j < count
        invariant count == spans.len(),
        decreases count - j,
    {
        let s = spans[j].0;
        let e = spans[j].1;
        let value = match text.get(s..e) { Some(t) => t, None => "" };
        if whole {
            command.push_str(" \"$");
            command.push_str(prefix);
            push_count(command, (j + 1) as u64);
            command.push_str("\"");
        } else {
            command.push_str(" && printf %s \"$");
            command.push_str(prefix);
            push_count(command, (j + 1) as u64);
            command.push_str("\" > ");
            command.push_str(SEAL_DIR);
            command.push_str(name);
            command.push_str("-");
            push_count(command, (j + 1) as u64);
        }
        if vars.len() > 1 {
            vars.push_str(",");
        }
        vars.push_str("\"");
        vars.push_str(prefix);
        push_count(vars, (j + 1) as u64);
        vars.push_str("\":");
        push_json_string(vars, value);
        j = j + 1;
    }
    if whole {
        command.push_str(" > ");
        command.push_str(SEAL_DIR);
        command.push_str(name);
    }
}

// The bash run push_writes built, on the session's computer, then (with a jq filter, passed the same way) jq over the
// whole file `whole` names. The run's events when it said it wrote them all, else none.
fn run_writes(command: String, vars: String, sandbox: &str, whole: &str, jq: &str) -> Option<String> {
    let mut command = command;
    let mut vars = vars;
    command.push_str(" && echo seed-sealed-ok");
    if whole.len() > 0 && jq.len() > 0 {
        command.push_str(" && jq -r \"$SEED_JQ\" ");
        command.push_str(SEAL_DIR);
        command.push_str(whole);
        if vars.len() > 1 {
            vars.push_str(",");
        }
        vars.push_str("\"SEED_JQ\":");
        push_json_string(&mut vars, jq);
    }
    vars.push_str("}");
    let mut body = String::from("{\"command\":\"bash\",\"args\":[\"-lc\",");
    push_json_string(&mut body, &command);
    body.push_str("],\"working_dir\":\"/home/tl-user\",\"timeout\":");
    push_count(&mut body, SEAL_SECONDS);
    body.push_str(",\"env\":");
    body.push_str(&vars);
    body.push_str("}");
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("Content-Type".to_string(), "application/json".to_string()));
    headers.push(("x-tensorlake-sandbox-id".to_string(), sandbox.to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::tensorlake_process, method: DoorMethod::Post, path: "processes/run".to_string(), headers,
        body: body.into_bytes(),
    });
    match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body: raw } = heard;
            let body = text_of(raw);
            if status >= 200 && status <= 299 && body.contains("seed-sealed-ok") { Some(body) } else { None }
        }
        _ => None,
    }
}

// A run's stdout and stderr lines, out of the process API's events (one JSON object a line, some after `data:`), but the
// write's own seed-sealed-ok; each stream stops growing past KEEP_BYTES. Lines are cut at newline bytes, which never fall
// inside a character.
fn run_output(body: &str) -> (String, String) {
    let mut stdout = String::new();
    let mut stderr = String::new();
    let bytes = body.as_bytes();
    let n = bytes.len();
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant n == bytes.len(), start <= i,
        decreases n - i,
    {
        if bytes[i] == 10 {
            match body.get(start..i) { Some(l) => output_line(l, &mut stdout, &mut stderr), None => {} }
            start = i + 1;
        }
        i = i + 1;
    }
    match body.get(start..n) { Some(l) => output_line(l, &mut stdout, &mut stderr), None => {} }
    (stdout, stderr)
}

// One event line, its `data:` taken off: `{"line": .., "stream": ..}` adds its line to its stream.
fn output_line(raw: &str, stdout: &mut String, stderr: &mut String) {
    let trimmed = raw.trim();
    let b = trimmed.as_bytes();
    let has_data = b.len() >= 5 && b[0] == 100 && b[1] == 97 && b[2] == 116 && b[3] == 97 && b[4] == 58;
    let line = if has_data { match trimmed.get(5..) { Some(rest) => rest.trim(), None => return } } else { trimmed };
    let bytes = line.as_bytes();
    let fields = match object_fields(bytes, 0) { Some(f) => f, None => return };
    let mut text = String::new();
    let mut has_text = false;
    let mut on_stderr = false;
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let at = fields[j].1;
        if key == "line" {
            match read_string(bytes, at) { Some((s, _)) => { text = s; has_text = true; } None => {} }
        } else if key == "stream" {
            match read_string(bytes, at) { Some((s, _)) => on_stderr = s.as_str() == "stderr", None => {} }
        }
        j = j + 1;
    }
    if !has_text || text.as_str() == "seed-sealed-ok" {
        return;
    }
    if on_stderr {
        if stderr.len() <= KEEP_BYTES {
            stderr.push_str(&text);
            stderr.push_str("\n");
        }
    } else if stdout.len() <= KEEP_BYTES {
        stdout.push_str(&text);
        stdout.push_str("\n");
    }
}

// ---- The session's computer, for an answer that needs it, as computer_door makes and wakes it (same API, same rules:
// a sandbox lives at most an hour, as the pool's rule says, 1,800 to 3,600 s and never without a timeout; a resume is
// waited on for at most STATUS_READS status reads). Its id only ever comes from Tensorlake's answer, so a model cannot
// name another sandbox.
const LIFETIME_SECONDS: u64 = 3_600;
const STATUS_READS: u64 = 40;

// The session's computer, running: made if it has none, woken if paused. "" when none could be made.
fn computer_for(sandbox: &str, paused: bool, call: &str) -> String {
    if sandbox.len() == 0 {
        return match make(call) { Some(id) => id, None => String::new() };
    }
    if paused {
        resume(sandbox);
    }
    sandbox.to_string()
}

fn json_headers() -> Vec<(String, String)> {
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("Content-Type".to_string(), "application/json".to_string()));
    headers
}

// One call to the sandbox API on `sandboxes/<id><rest>`: its status, or 0 when the door gave no answer.
fn sandbox_call(method: DoorMethod, sandbox: &str, rest: &str, body: String) -> u64 {
    let mut path = String::from("sandboxes/");
    path.push_str(sandbox);
    path.push_str(rest);
    let reply = door_call(DoorRequest {
        destination: DoorDestination::tensorlake, method, path, headers: json_headers(), body: body.into_bytes(),
    });
    match reply {
        DoorReply::Answered(heard) => heard.status,
        _ => 0,
    }
}

// A sandbox name from the call that needs one: "paw-" and the call id's letters and digits, lower case.
fn name_of(call: &str) -> String {
    let mut name = String::from("paw-");
    let bytes = call.as_bytes();
    let n = bytes.len();
    let mut kept: usize = 0;
    let mut i: usize = 0;
    while i < n && kept < 40
        invariant n == bytes.len(),
        decreases n - i,
    {
        let c = bytes[i];
        if c >= 48 && c <= 57 {
            name.push_str(digit_text((c - 48) as u64));
            kept = kept + 1;
        } else if (c >= 97 && c <= 122) || (c >= 65 && c <= 90) {
            let lower = if c <= 90 { c + 32 } else { c };
            name.push_str(letter_text(lower));
            kept = kept + 1;
        }
        i = i + 1;
    }
    name
}

fn letter_text(c: u8) -> &'static str {
    match c {
        97 => "a", 98 => "b", 99 => "c", 100 => "d", 101 => "e", 102 => "f", 103 => "g", 104 => "h", 105 => "i",
        106 => "j", 107 => "k", 108 => "l", 109 => "m", 110 => "n", 111 => "o", 112 => "p", 113 => "q", 114 => "r",
        115 => "s", 116 => "t", 117 => "u", 118 => "v", 119 => "w", 120 => "x", 121 => "y", _ => "z",
    }
}

// Makes a named sandbox (a name is what lets Tensorlake suspend and resume it) and waits until it runs.
fn make(call: &str) -> Option<String> {
    let mut body = String::from("{\"name\":");
    push_json_string(&mut body, &name_of(call));
    body.push_str(",\"image\":\"tensorlake/ubuntu-minimal\",\"resources\":{\"cpus\":1,\"memory_mb\":2048},\"timeout_secs\":");
    push_count(&mut body, LIFETIME_SECONDS);
    body.push_str("}");
    let reply = door_call(DoorRequest {
        destination: DoorDestination::tensorlake, method: DoorMethod::Post, path: "sandboxes".to_string(), headers: json_headers(),
        body: body.into_bytes(),
    });
    let id = match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body: raw } = heard;
            let body = text_of(raw);
            if status < 200 || status > 299 {
                return None;
            }
            match sandbox_id_of(&body) { Some(id) => id, None => return None }
        }
        _ => return None,
    };
    if wait_running(&id) { Some(id) } else { None }
}

fn sandbox_id_of(body: &str) -> Option<String> {
    let bytes = body.as_bytes();
    let fields = match object_fields(bytes, skip_ws(bytes, 0)) { Some(f) => f, None => return None };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == "sandbox_id" {
            return match read_string(bytes, fields[j].1) { Some((s, _)) => if s.len() > 0 { Some(s) } else { None }, None => None };
        }
        j = j + 1;
    }
    None
}

// A resume sent while the sandbox is still suspending is refused, so it waits for "suspended" and asks again, twice.
fn resume(sandbox: &str) {
    let mut tries: u64 = 0;
    while tries < 3
        decreases 3 - tries,
    {
        let status = sandbox_call(DoorMethod::Post, sandbox, "/resume", String::new());
        if status >= 200 && status <= 299 {
            let _ = wait_running(sandbox);
            return;
        }
        if !wait_for(sandbox, "\"status\":\"suspended\"") {
            return;
        }
        tries = tries + 1;
    }
}

fn wait_running(sandbox: &str) -> bool {
    wait_for(sandbox, "\"status\":\"running\"")
}

// Reads the sandbox until its record says `word`, at most STATUS_READS times.
fn wait_for(sandbox: &str, word: &str) -> bool {
    let mut path = String::from("sandboxes/");
    path.push_str(sandbox);
    let mut k: u64 = 0;
    while k < STATUS_READS
        decreases STATUS_READS - k,
    {
        let reply = door_call(DoorRequest {
            destination: DoorDestination::tensorlake, method: DoorMethod::Get, path: path.clone(), headers: json_headers(),
            body: Vec::new(),
        });
        match reply {
            DoorReply::Answered(heard) => {
                let DoorAnswer { status, headers: _, body: raw } = heard;
                let body = text_of(raw);
                if status >= 200 && status <= 299 && body.contains(word) {
                    return true;
                }
            }
            _ => {}
        }
        k = k + 1;
    }
    false
}

fn power_of_ten(k: u64) -> u64 {
    match k {
        0 => 1, 1 => 10, 2 => 100, 3 => 1_000, 4 => 10_000, 5 => 100_000, 6 => 1_000_000, 7 => 10_000_000,
        8 => 100_000_000, _ => 1_000_000_000,
    }
}

// n in decimal, at least one digit. n is at most 9_999_999_999 by its callers' bounds.
fn push_count(b: &mut String, n: u64) {
    let mut started = false;
    let mut k: u64 = 10;
    while k > 0
        decreases k,
    {
        k = k - 1;
        let p = power_of_ten(k);
        let digit = if p > 0 { (n / p) % 10 } else { 0 };
        if digit != 0 || started || k == 0 {
            b.push_str(digit_text(digit));
            started = true;
        }
    }
}

// ---- Credentials. A credential is a run of three base64url segments joined by dots, the first at least 8 bytes and the
// other two at least 16: the shape of a JWT, and of every clone password, upload link and open link the connector hands
// out. What is kept off the record is the whole word holding one (a URL, say), up to a space, a quote, a backslash, a
// backtick or an angle bracket.

fn is_seg(c: u8) -> bool {
    (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 45 || c == 95
}

fn is_stop(c: u8) -> bool {
    c == 32 || c == 9 || c == 10 || c == 13 || c == 34 || c == 39 || c == 92 || c == 60 || c == 62 || c == 96
}

// Where a credential that starts at `at` ends, if one starts there.
fn token_end(bytes: &[u8], at: usize) -> Option<usize> {
    let n = bytes.len();
    if at >= n {
        return None;
    }
    let mut i: usize = at;
    let mut end: usize = n;
    let mut part: usize = 0;
    let mut part_start: usize = at;
    while i < n
        invariant n == bytes.len(), at <= part_start, part_start <= i, i <= n, part_start <= end, end <= n, end == n || i == n, part <= 2,
        decreases n - i,
    {
        let c = bytes[i];
        let need: usize = if part == 0 { 8 } else { 16 };
        if is_seg(c) {
            i = i + 1;
        } else if c == 46 && part < 2 && i - part_start >= need {
            part = part + 1;
            i = i + 1;
            part_start = i;
        } else {
            end = i;
            i = n;
        }
    }
    if part == 2 && end - part_start >= 16 { Some(end) } else { None }
}

// The start and end of every word in `text` holding a credential, in order and apart.
fn credential_spans(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut spans: Vec<(usize, usize)> = Vec::new();
    let mut last: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant n == bytes.len(), last <= i, i <= n,
        decreases n - i,
    {
        let starts = is_seg(bytes[i]) && (i == 0 || !is_seg(bytes[i - 1]));
        let found = if starts { token_end(bytes, i) } else { None };
        match found {
            Some(e) => {
                let mut s: usize = i;
                while s > last && !is_stop(bytes[s - 1])
                    invariant n == bytes.len(), last <= s, s <= i, i < n,
                    decreases s,
                {
                    s = s - 1;
                }
                let mut r: usize = if e > i && e <= n { e } else { i + 1 };
                while r < n && !is_stop(bytes[r])
                    invariant n == bytes.len(), i < r, r <= n,
                    decreases n - r,
                {
                    r = r + 1;
                }
                spans.push((s, r));
                last = r;
                i = r;
            }
            None => {
                i = i + 1;
            }
        }
    }
    spans
}
