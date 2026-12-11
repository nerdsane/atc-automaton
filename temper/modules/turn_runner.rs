// turn_runner does one thing: it sends one model turn to the session's provider and answers what came back. The
// history it is handed is provider-neutral; this module writes it in the provider's own wire format:
//   openai              Chat Completions (`chat/completions`), the key in Authorization (codex_api_key)
//   anthropic           Messages (`messages`), the key in x-api-key (anthropic_api_key)
//   codex               one headless Codex run on the person's ChatGPT sign-in, in the turn's unikon-agent sandbox (below)
// Each key is put in place by its door, out of this module's sight. The spec, not this module, turns the answer into a
// move: stop "tool_use" -> answered_tools, "end" -> answered or compacted, anything else (an error status, an unreadable
// reply) -> turn_refused with the reason in `stop` and the start of the provider's body in `text`.
//
// Two tools, each offered only when the agent holds it: `bash`, run on the session's computer, and `unikon`, one UniKon
// connector call made by unikon_door with no computer. Limits, each with its
// reason: one model request per turn (a codex turn adds its sandbox's make and delete); max_tokens is the agent's, at least 1 as providers ask;
// an error body is kept to 600 bytes, enough to say why and small beside the session's row.

const BASH_DESCRIPTION: &'static str = "Run one bash command on your own computer (a persistent Linux sandbox with your \
workspace in /home/tl-user). It answers the exit code, stdout and stderr, each cut at 8 KiB, so send long output to a file and read it with grep or sed -n. Each command runs at most 120 seconds.";
const UNIKON_DESCRIPTION: &'static str = "Call one UniKon connector tool directly, as your owner: tool is its name (such as \
find_app, inspect_app, use_app, wait_for_app, evolve_app, set_app_interface, construct_app, get_upload_urls, \
construction_manual), arguments its JSON arguments, exactly as the connector takes them. It answers the tool's text. \
Send tool list_tools for every tool and what it does. An answer past 6 KiB is cut, and put whole on your computer. When \
you know an answer's shape and need only part of it, add jq, a jq filter: it runs there over the whole answer, and you \
get its output instead. Leave jq out the first time you read something, so you see its shape.";
const COMPACT_ASK: &'static str = "Summarize this conversation so far for yourself: the task, what was done, what was \
learned, and what is left. This summary will replace the conversation.";
const ERROR_KEEP: usize = 600;
// An older tool result goes to the model cut to OLD_RESULT_KEEP bytes. The model has already read it and the session
// keeps it whole, and resending every 32 KiB read on every step is what made one long turn cost over a million tokens.
// The cut line moves in strides of TRIM_STRIDE entries, so the prefix a provider caches changes once a stride, not each
// step; the last RECENT_ENTRIES entries always go whole.
const RECENT_ENTRIES: usize = 8;
const TRIM_STRIDE: usize = 16;
const OLD_RESULT_KEEP: usize = 1500;
const OLD_RESULT_NOTE: &'static str = "\n(An older result, cut here to save tokens. Make the call again if you need it whole.)";
// Anthropic models cache a prompt only where it is marked: the soul (with the tools before it) and the newest entry,
// so each step reads the steps before it from the cache.
const CACHE_MARK: &'static str = ",\"cache_control\":{\"type\":\"ephemeral\"}";

// Every answer carries the epoch (the run) it was asked in, so the spec moves nothing on an answer to a run a stop ended.
pub fn call(input: Input) -> Option<Answer> {
    let epoch = input.epoch;
    match reply_to(input) {
        Some(mut answer) => {
            answer.epoch = epoch;
            Some(answer)
        }
        None => None,
    }
}

fn reply_to(input: Input) -> Option<Answer> {
    let pics = pictures_now(&input);
    if input.provider.as_str() == "codex" {
        return codex_turn(&input, &pics);
    }
    let anthropic = input.provider.as_str() == "anthropic";
    let body = if anthropic { anthropic_body(&input, &pics) } else { chat_body(&input, &pics) };
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    let reply = if anthropic {
        headers.push(("anthropic-version".to_string(), "2023-06-01".to_string()));
        door_call(DoorRequest {
            destination: DoorDestination::anthropic, method: DoorMethod::Post, path: "messages".to_string(), headers, body: body.into_bytes(),
        })
    } else {
        door_call(DoorRequest {
            destination: DoorDestination::openai, method: DoorMethod::Post, path: "chat/completions".to_string(), headers, body: body.into_bytes(),
        })
    };
    match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body: raw } = heard;
            let body = text_of(raw);
            if status < 200 || status > 299 {
                return Some(failed_answer(status, &body));
            }
            let read = if anthropic { anthropic_reply(&body) } else { chat_reply(&body) };
            match read {
                Some(answer) => Some(answer),
                None => Some(failed_answer(0, &body)),
            }
        }
        // Failed, refused and unknown end the run as such; the spec's failed path takes them.
        _ => None,
    }
}

fn empty_answer() -> Answer {
    Answer {
        message: String::new(), stop: String::new(), text: String::new(), call_ids: Vec::new(), call_names: Vec::new(),
        call_args: Vec::new(), tokens_in: 0, tokens_out: 0, tokens_cached: 0, epoch: 0, kept: Vec::new(),
    }
}

// status 0 is a 2xx reply this module could not read.
fn failed_answer(status: u64, body: &str) -> Answer {
    let mut answer = empty_answer();
    if status == 0 {
        answer.stop.push_str("unreadable");
    } else {
        let m = if status > 999 { 999 } else { status };
        answer.stop.push_str("http_");
        answer.stop.push_str(digit_text(m / 100));
        answer.stop.push_str(digit_text((m / 10) % 10));
        answer.stop.push_str(digit_text(m % 10));
    }
    answer.text = cut_at_ascii(body, ERROR_KEEP);
    answer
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

// The index below which tool results are sent cut.
fn trim_line(count: usize) -> usize {
    if count <= RECENT_ENTRIES + TRIM_STRIDE { 0 } else { ((count - RECENT_ENTRIES) / TRIM_STRIDE) * TRIM_STRIDE }
}

// The text an entry is sent with: whole, or cut when it is an older tool result.
fn sent_content(e: &Input_history_item, old: bool) -> String {
    if old && e.role.as_str() == "tool" && e.content.len() > OLD_RESULT_KEEP {
        let mut s = cut_at_ascii(&e.content, OLD_RESULT_KEEP);
        s.push_str(OLD_RESULT_NOTE);
        s
    } else {
        e.content.as_str().to_string()
    }
}

// a + b, each held to a trillion, so no provider's count can overflow it.
fn added_tokens(a: i64, b: u64) -> i64 {
    let c: i64 = if b > 1_000_000_000_000 { 1_000_000_000_000 } else { b as i64 };
    if a < 0 || a > 1_000_000_000_000 { c } else { a + c }
}

fn bounded_tokens(n: i64) -> u64 {
    if n < 1 { 1 } else if n > 999_999 { 999_999 } else { n as u64 }
}

// A tool call's input as JSON text: what the model wrote, or an empty object.
fn args_or_empty(args: &str) -> &str {
    if args.trim().len() == 0 { "{}" } else { args }
}

// ---- Chat Completions (openai)

fn chat_body(input: &Input, pics: &(usize, Vec<String>)) -> String {
    let none: Vec<String> = Vec::new();
    let mut b = String::new();
    b.push_str("{\"model\":");
    push_json_string(&mut b, &input.model);
    // OpenAI's newer models take max_completion_tokens and refuse max_tokens.
    b.push_str(",\"max_completion_tokens\":");
    push_count(&mut b, bounded_tokens(input.max_tokens));
    if (input.computer || input.unikon) && !input.compact {
        b.push_str(",\"tools\":[");
        if input.computer {
            b.push_str("{\"type\":\"function\",\"function\":{\"name\":\"bash\",\"description\":");
            push_json_string(&mut b, BASH_DESCRIPTION);
            b.push_str(",\"parameters\":{\"type\":\"object\",\"properties\":{\"command\":{\"type\":\"string\"}},\"required\":[\"command\"]}}}");
        }
        if input.unikon {
            if input.computer {
                b.push_str(",");
            }
            b.push_str("{\"type\":\"function\",\"function\":{\"name\":\"unikon\",\"description\":");
            push_json_string(&mut b, UNIKON_DESCRIPTION);
            b.push_str(",\"parameters\":{\"type\":\"object\",\"properties\":{\"tool\":{\"type\":\"string\"},\"arguments\":{\"type\":\"object\"},\"jq\":{\"type\":\"string\"}},\"required\":[\"tool\"]}}}");
        }
        b.push_str("]");
    }
    b.push_str(",\"messages\":[");
    let mut first = true;
    if input.soul.len() > 0 {
        b.push_str("{\"role\":\"system\",\"content\":");
        push_json_string(&mut b, &input.soul);
        b.push_str("}");
        first = false;
    }
    let count = input.history.len();
    let line = trim_line(count);
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(),
        decreases count - j,
    {
        if !first {
            b.push_str(",");
        }
        push_chat_entry(&mut b, &input.history[j], j < line, if j == pics.0 { &pics.1 } else { &none });
        first = false;
        j = j + 1;
    }
    if input.compact {
        if !first {
            b.push_str(",");
        }
        b.push_str("{\"role\":\"user\",\"content\":");
        push_json_string(&mut b, COMPACT_ASK);
        b.push_str("}");
    }
    b.push_str("]}");
    b
}

fn push_chat_entry(b: &mut String, e: &Input_history_item, old: bool, urls: &Vec<String>) {
    let role = e.role.as_str();
    if role == "tool" {
        b.push_str("{\"role\":\"tool\",\"tool_call_id\":");
        push_json_string(b, &e.call_id);
        b.push_str(",\"content\":");
        push_json_string(b, &sent_content(e, old));
        b.push_str("}");
    } else if role == "assistant" {
        b.push_str("{\"role\":\"assistant\",\"content\":");
        push_json_string(b, &e.content);
        let calls = e.call_ids.len();
        if calls > 0 && e.call_names.len() == calls && e.call_args.len() == calls {
            b.push_str(",\"tool_calls\":[");
            let mut k: usize = 0;
            while k < calls
                invariant calls == e.call_ids.len(), calls == e.call_names.len(), calls == e.call_args.len(),
                decreases calls - k,
            {
                if k > 0 {
                    b.push_str(",");
                }
                b.push_str("{\"id\":");
                push_json_string(b, &e.call_ids[k]);
                b.push_str(",\"type\":\"function\",\"function\":{\"name\":");
                push_json_string(b, &e.call_names[k]);
                b.push_str(",\"arguments\":");
                push_json_string(b, args_or_empty(&e.call_args[k]));
                b.push_str("}}");
                k = k + 1;
            }
            b.push_str("]");
        }
        b.push_str("}");
    } else if urls.len() > 0 {
        b.push_str("{\"role\":\"user\",\"content\":[{\"type\":\"text\",\"text\":");
        push_json_string(b, &e.content);
        b.push_str("}");
        let n = urls.len();
        let mut k: usize = 0;
        while k < n
            invariant n == urls.len(),
            decreases n - k,
        {
            b.push_str(",{\"type\":\"image_url\",\"image_url\":{\"url\":");
            push_json_string(b, &urls[k]);
            b.push_str(",\"detail\":\"high\"}}");
            k = k + 1;
        }
        b.push_str("]}");
    } else {
        b.push_str("{\"role\":\"user\",\"content\":");
        push_json_string(b, &e.content);
        b.push_str("}");
    }
}

fn chat_reply(body: &str) -> Option<Answer> {
    let bytes = body.as_bytes();
    let top = match object_fields(bytes, skip_ws(bytes, 0)) { Some(f) => f, None => return None };
    let mut answer = empty_answer();
    let mut finish = String::new();
    let count = top.len();
    let mut j: usize = 0;
    while j < count
        invariant count == top.len(),
        decreases count - j,
    {
        let key = top[j].0.as_str();
        let at = top[j].1;
        if key == "id" {
            match read_string(bytes, at) { Some((s, _)) => answer.message = s, None => {} }
        } else if key == "usage" {
            match object_fields(bytes, at) {
                Some(usage) => {
                    let uses = usage.len();
                    let mut u: usize = 0;
                    while u < uses
                        invariant uses == usage.len(),
                        decreases uses - u,
                    {
                        let name = usage[u].0.as_str();
                        if name == "prompt_tokens" {
                            answer.tokens_in = read_count(bytes, usage[u].1) as i64;
                        } else if name == "completion_tokens" {
                            answer.tokens_out = read_count(bytes, usage[u].1) as i64;
                        } else if name == "prompt_tokens_details" {
                            answer.tokens_cached = cached_of(bytes, usage[u].1);
                        }
                        u = u + 1;
                    }
                }
                None => {}
            }
        } else if key == "choices" {
            let choices = match array_items(bytes, at) { Some(items) => items, None => return None };
            if choices.len() > 0 {
                match read_choice(bytes, choices[0].0, &mut answer) { Some(f) => finish = f, None => return None }
            }
        }
        j = j + 1;
    }
    let f = finish.as_str();
    if answer.call_ids.len() > 0 && (f == "tool_calls" || f == "stop") {
        answer.stop.push_str("tool_use");
    } else if f == "stop" || f == "length" {
        answer.stop.push_str("end");
    } else {
        answer.stop.push_str("finish_");
        answer.stop.push_str(f);
    }
    Some(answer)
}

// prompt_tokens_details.cached_tokens, or 0.
fn cached_of(bytes: &[u8], at: usize) -> i64 {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return 0 };
    let count = fields.len();
    let mut cached: i64 = 0;
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == "cached_tokens" {
            cached = read_count(bytes, fields[j].1) as i64;
        }
        j = j + 1;
    }
    cached
}

// One choice: its message's text and tool calls go into the answer; it answers the finish reason.
fn read_choice(bytes: &[u8], at: usize, answer: &mut Answer) -> Option<String> {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return None };
    let mut finish = String::new();
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let vat = fields[j].1;
        if key == "finish_reason" {
            match read_string(bytes, vat) { Some((s, _)) => finish = s, None => {} }
        } else if key == "message" {
            if !read_chat_message(bytes, vat, answer) {
                return None;
            }
        }
        j = j + 1;
    }
    Some(finish)
}

fn read_chat_message(bytes: &[u8], at: usize, answer: &mut Answer) -> bool {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return false };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let vat = fields[j].1;
        if key == "content" {
            // null when the message only calls tools.
            match read_string(bytes, vat) { Some((s, _)) => answer.text = s, None => {} }
        } else if key == "tool_calls" {
            let calls = match array_items(bytes, vat) { Some(items) => items, None => return false };
            let many = calls.len();
            let mut k: usize = 0;
            while k < many
                invariant many == calls.len(),
                decreases many - k,
            {
                if !read_chat_call(bytes, calls[k].0, answer) {
                    return false;
                }
                k = k + 1;
            }
        }
        j = j + 1;
    }
    true
}

// One tool call: {"id", "type", "function": {"name", "arguments": "<JSON text>"}}.
fn read_chat_call(bytes: &[u8], at: usize, answer: &mut Answer) -> bool {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return false };
    let mut id = String::new();
    let mut name = String::new();
    let mut args = String::new();
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let vat = fields[j].1;
        if key == "id" {
            match read_string(bytes, vat) { Some((s, _)) => id = s, None => return false }
        } else if key == "function" {
            let inner = match object_fields(bytes, vat) { Some(f) => f, None => return false };
            let parts = inner.len();
            let mut p: usize = 0;
            while p < parts
                invariant parts == inner.len(),
                decreases parts - p,
            {
                let part = inner[p].0.as_str();
                if part == "name" {
                    match read_string(bytes, inner[p].1) { Some((s, _)) => name = s, None => return false }
                } else if part == "arguments" {
                    match read_string(bytes, inner[p].1) { Some((s, _)) => args = s, None => return false }
                }
                p = p + 1;
            }
        }
        j = j + 1;
    }
    if id.len() == 0 || name.len() == 0 {
        return false;
    }
    answer.call_ids.push(id);
    answer.call_names.push(name);
    answer.call_args.push(args);
    true
}

// ---- Messages (anthropic)

fn anthropic_body(input: &Input, pics: &(usize, Vec<String>)) -> String {
    let none: Vec<String> = Vec::new();
    let mut b = String::new();
    b.push_str("{\"model\":");
    push_json_string(&mut b, &input.model);
    b.push_str(",\"max_tokens\":");
    push_count(&mut b, bounded_tokens(input.max_tokens));
    if input.soul.len() > 0 {
        b.push_str(",\"system\":[{\"type\":\"text\",\"text\":");
        push_json_string(&mut b, &input.soul);
        b.push_str(CACHE_MARK);
        b.push_str("}]");
    }
    if (input.computer || input.unikon) && !input.compact {
        b.push_str(",\"tools\":[");
        if input.computer {
            b.push_str("{\"name\":\"bash\",\"description\":");
            push_json_string(&mut b, BASH_DESCRIPTION);
            b.push_str(",\"input_schema\":{\"type\":\"object\",\"properties\":{\"command\":{\"type\":\"string\"}},\"required\":[\"command\"]}}");
        }
        if input.unikon {
            if input.computer {
                b.push_str(",");
            }
            b.push_str("{\"name\":\"unikon\",\"description\":");
            push_json_string(&mut b, UNIKON_DESCRIPTION);
            b.push_str(",\"input_schema\":{\"type\":\"object\",\"properties\":{\"tool\":{\"type\":\"string\"},\"arguments\":{\"type\":\"object\"},\"jq\":{\"type\":\"string\"}},\"required\":[\"tool\"]}}");
        }
        b.push_str("]");
    }
    // Anthropic joins consecutive turns of one role into one, so each entry may be its own message.
    b.push_str(",\"messages\":[");
    let mut first = true;
    let count = input.history.len();
    let line = trim_line(count);
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(),
        decreases count - j,
    {
        if !first {
            b.push_str(",");
        }
        push_anthropic_entry(&mut b, &input.history[j], j < line, j + 1 == count && !input.compact, if j == pics.0 { &pics.1 } else { &none });
        first = false;
        j = j + 1;
    }
    if input.compact || first {
        if !first {
            b.push_str(",");
        }
        b.push_str("{\"role\":\"user\",\"content\":");
        push_json_string(&mut b, COMPACT_ASK);
        b.push_str("}");
    }
    b.push_str("]}");
    b
}

fn push_anthropic_entry(b: &mut String, e: &Input_history_item, old: bool, mark: bool, urls: &Vec<String>) {
    let role = e.role.as_str();
    if role == "tool" {
        b.push_str("{\"role\":\"user\",\"content\":[{\"type\":\"tool_result\",\"tool_use_id\":");
        push_json_string(b, &e.call_id);
        b.push_str(",\"content\":");
        push_json_string(b, &sent_content(e, old));
        if mark {
            b.push_str(CACHE_MARK);
        }
        b.push_str("}]}");
    } else if role == "assistant" {
        b.push_str("{\"role\":\"assistant\",\"content\":[");
        let calls = e.call_ids.len();
        let has_calls = calls > 0 && e.call_names.len() == calls && e.call_args.len() == calls;
        let mut wrote = false;
        if e.content.len() > 0 || !has_calls {
            b.push_str("{\"type\":\"text\",\"text\":");
            if e.content.len() > 0 { push_json_string(b, &e.content); } else { b.push_str("\"(no text)\""); }
            b.push_str("}");
            wrote = true;
        }
        if has_calls {
            let mut k: usize = 0;
            while k < calls
                invariant calls == e.call_ids.len(), calls == e.call_names.len(), calls == e.call_args.len(),
                decreases calls - k,
            {
                if wrote {
                    b.push_str(",");
                }
                b.push_str("{\"type\":\"tool_use\",\"id\":");
                push_json_string(b, &e.call_ids[k]);
                b.push_str(",\"name\":");
                push_json_string(b, &e.call_names[k]);
                b.push_str(",\"input\":");
                b.push_str(args_or_empty(&e.call_args[k]));
                b.push_str("}");
                wrote = true;
                k = k + 1;
            }
        }
        b.push_str("]}");
    } else {
        b.push_str("{\"role\":\"user\",\"content\":[");
        let n = urls.len();
        let mut k: usize = 0;
        while k < n
            invariant n == urls.len(),
            decreases n - k,
        {
            b.push_str("{\"type\":\"image\",\"source\":{\"type\":\"url\",\"url\":");
            push_json_string(b, &urls[k]);
            b.push_str("}},");
            k = k + 1;
        }
        b.push_str("{\"type\":\"text\",\"text\":");
        push_json_string(b, &e.content);
        if mark {
            b.push_str(CACHE_MARK);
        }
        b.push_str("}]}");
    }
}

fn anthropic_reply(body: &str) -> Option<Answer> {
    let bytes = body.as_bytes();
    let top = match object_fields(bytes, skip_ws(bytes, 0)) { Some(f) => f, None => return None };
    let mut answer = empty_answer();
    let mut reason = String::new();
    let count = top.len();
    let mut j: usize = 0;
    while j < count
        invariant count == top.len(),
        decreases count - j,
    {
        let key = top[j].0.as_str();
        let at = top[j].1;
        if key == "id" {
            match read_string(bytes, at) { Some((s, _)) => answer.message = s, None => {} }
        } else if key == "stop_reason" {
            match read_string(bytes, at) { Some((s, _)) => reason = s, None => {} }
        } else if key == "usage" {
            match object_fields(bytes, at) {
                Some(usage) => {
                    let uses = usage.len();
                    let mut u: usize = 0;
                    while u < uses
                        invariant uses == usage.len(),
                        decreases uses - u,
                    {
                        let name = usage[u].0.as_str();
                        // input_tokens leaves out what was read from or written to the cache; tokens_in is all three.
                        if name == "input_tokens" || name == "cache_creation_input_tokens" {
                            answer.tokens_in = added_tokens(answer.tokens_in, read_count(bytes, usage[u].1));
                        } else if name == "cache_read_input_tokens" {
                            let read = read_count(bytes, usage[u].1);
                            answer.tokens_in = added_tokens(answer.tokens_in, read);
                            answer.tokens_cached = added_tokens(0, read);
                        } else if name == "output_tokens" {
                            answer.tokens_out = read_count(bytes, usage[u].1) as i64;
                        }
                        u = u + 1;
                    }
                }
                None => {}
            }
        } else if key == "content" {
            let blocks = match array_items(bytes, at) { Some(items) => items, None => return None };
            let many = blocks.len();
            let mut k: usize = 0;
            while k < many
                invariant many == blocks.len(),
                decreases many - k,
            {
                if !read_block(body, bytes, blocks[k].0, &mut answer) {
                    return None;
                }
                k = k + 1;
            }
        }
        j = j + 1;
    }
    let r = reason.as_str();
    if r == "tool_use" && answer.call_ids.len() > 0 {
        answer.stop.push_str("tool_use");
    } else if r == "end_turn" || r == "max_tokens" || r == "stop_sequence" {
        answer.stop.push_str("end");
    } else {
        answer.stop.push_str("stop_");
        answer.stop.push_str(r);
    }
    Some(answer)
}

// One content block: text is joined into the answer's text; tool_use gives one call, its input kept as raw JSON.
fn read_block(body: &str, bytes: &[u8], at: usize, answer: &mut Answer) -> bool {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return false };
    let mut kind = String::new();
    let mut text = String::new();
    let mut id = String::new();
    let mut name = String::new();
    let mut args = String::new();
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        if key == "input" {
            args = match body.get(fields[j].1..fields[j].2) { Some(raw) => raw.to_string(), None => return false };
        } else if key == "type" || key == "text" || key == "id" || key == "name" {
            let value = match read_string(bytes, fields[j].1) { Some((s, _)) => s, None => return false };
            if key == "type" { kind = value; } else if key == "text" { text = value; } else if key == "id" { id = value; } else { name = value; }
        }
        j = j + 1;
    }
    if kind.as_str() == "text" {
        if answer.text.len() > 0 {
            answer.text.push_str("\n");
        }
        answer.text.push_str(&text);
    } else if kind.as_str() == "tool_use" {
        answer.call_ids.push(id);
        answer.call_names.push(name);
        answer.call_args.push(args);
    }
    true
}

// ---- Codex (the person's ChatGPT sign-in): the Responses API at ChatGPT's Codex backend
//
// A model turn with provider "codex" is one Responses call through the `chatgpt` door, whose middleware (door_auth)
// puts the person's ChatGPT sign-in in place at send time: its access token and account id, out of this module's
// sight. The tools are the Responses API's own function tools, so the model calls them natively and Seed runs them as
// it runs any provider's. The backend answers only as a stream of server-sent events; the door hands the whole stream
// over when it ends, and this module reads its one terminal event (response.completed, .incomplete or .failed), which
// holds the reply's every output item and its usage.
//
// Limits, each with its reason: the kernel hands a module at most 1 MiB of one reply (MODULE_REPLY_JOURNALED), and the
// stream spends about 250 bytes on each output token (one event per delta), so a
// reply is held to CODEX_OUTPUT_TOKENS tokens and the model is told to send anything bigger in parts; a reply cut
// there ends the turn, saying so. The model is the agent's, or Codex's own default for a ChatGPT sign-in when the agent
// names only "codex", at that model's default effort, as Codex itself sends it.
const CODEX_MODEL: &'static str = "gpt-6.2-sol";
const CODEX_EFFORT: &'static str = "low";
const CODEX_OUTPUT_TOKENS: u64 = 3500;
const CODEX_BOUND: &'static str = "\n\nEach reply of yours, its text and every call's input together, holds at most about \
12,000 characters. Send anything bigger in parts, over several calls (append to a file with bash, one part a call).";
// A result goes whole once, in the round after the call that made it; every earlier result and call input is cut to
// CODEX_SEEN_KEEP bytes. On 28 Nov a 100-step session sent Codex about 170 KB a step, most of it answers it had read.
const CODEX_SEEN_KEEP: usize = 1200;

fn codex_turn(input: &Input, pics: &(usize, Vec<String>)) -> Option<Answer> {
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    headers.push(("accept".to_string(), "text/event-stream".to_string()));
    let key = prefix_key(input);
    headers.push(("session-id".to_string(), key.clone()));
    headers.push(("thread-id".to_string(), key));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::chatgpt, method: DoorMethod::Post, path: "responses".to_string(), headers,
        body: responses_body(input, pics).into_bytes(),
    });
    let mut answer = match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body: raw } = heard;
            let body = text_of(raw);
            if status < 200 || status > 299 {
                return Some(failed_answer(status, &body));
            }
            match responses_reply(&body) {
                Some(answer) => answer,
                None => failed_answer(0, &body),
            }
        }
        // Failed, refused and unknown end the run as such; the spec's failed path takes them.
        _ => return None,
    };
    if answer.stop.as_str() == "tool_use" || answer.stop.as_str() == "end" {
        answer.kept = kept_history(input);
    }
    Some(answer)
}

// The prompt cache key, sent as prompt_cache_key and in session-id and thread-id as Codex sends them: what every
// request's prefix is, the agent's soul (after the tools), so a session's first step finds the prefix the agent's other
// sessions cached. Keyed per conversation, a new session cached 0 tokens; on 29 Nov, keyed so, the second and third of
// three one-ask sessions cached 2,944 of about 3,025 (the backend keeps no conversation: store is false). "seed-p-" and
// up to 40 letters and digits of the soul. A step past the prefix still finds its conversation's longer prefix.
fn prefix_key(input: &Input) -> String {
    let bytes = input.soul.as_bytes();
    let n = bytes.len();
    let mut key: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < n && key.len() < 40
        invariant n == bytes.len(),
        decreases n - i,
    {
        let c = bytes[i];
        if (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) {
            key.push(c);
        }
        i = i + 1;
    }
    let mut named = String::from("seed-p-");
    named.push_str(&text_of(key));
    named
}

fn push_function_tool(b: &mut String, name: &str, description: &str, properties: &str, required: &str) {
    b.push_str("{\"type\":\"function\",\"name\":");
    push_json_string(b, name);
    b.push_str(",\"description\":");
    push_json_string(b, description);
    b.push_str(",\"strict\":false,\"parameters\":{\"type\":\"object\",\"properties\":");
    b.push_str(properties);
    b.push_str(",\"required\":[");
    b.push_str(required);
    b.push_str("]}}");
}

fn push_input_text(b: &mut String, role: &str, text: &str) {
    b.push_str("{\"type\":\"message\",\"role\":");
    push_json_string(b, role);
    b.push_str(if role == "assistant" { ",\"content\":[{\"type\":\"output_text\",\"text\":" } else { ",\"content\":[{\"type\":\"input_text\",\"text\":" });
    push_json_string(b, text);
    b.push_str("}]}");
}

// Whether an earlier assistant entry made the call `id`: a result goes as the call's output only then (the API refuses an
// output with no call), else as the person's words.
fn called_before(input: &Input, before: usize, id: &str) -> bool {
    let count = input.history.len();
    let end = if before < count { before } else { count };
    let mut j: usize = 0;
    while j < end
        invariant count == input.history.len(), end <= count,
        decreases end - j,
    {
        let e = &input.history[j];
        if e.role.as_str() == "assistant" {
            let calls = e.call_ids.len();
            let mut k: usize = 0;
            while k < calls
                invariant calls == e.call_ids.len(),
                decreases calls - k,
            {
                if e.call_ids[k].as_str() == id {
                    return true;
                }
                k = k + 1;
            }
        }
        j = j + 1;
    }
    false
}

// One history entry as Responses input items. `old` marks one the model has already read, sent cut.
fn push_responses_entry(b: &mut String, input: &Input, e: &Input_history_item, j: usize, old: bool, first: &mut bool, urls: &Vec<String>) {
    let role = e.role.as_str();
    if role == "tool" {
        if !*first {
            b.push_str(",");
        }
        *first = false;
        if e.call_id.len() > 0 && called_before(input, j, &e.call_id) {
            b.push_str("{\"type\":\"function_call_output\",\"call_id\":");
            push_json_string(b, &e.call_id);
            b.push_str(",\"output\":");
            push_json_string(b, &seen_text(&e.content, old));
            b.push_str("}");
        } else {
            let mut said = String::from("[result of ");
            said.push_str(&e.call_id);
            said.push_str("]\n");
            said.push_str(&seen_text(&e.content, old));
            push_input_text(b, "user", &said);
        }
    } else if role == "assistant" {
        if e.content.len() > 0 {
            if !*first {
                b.push_str(",");
            }
            *first = false;
            push_input_text(b, "assistant", &e.content);
        }
        let calls = e.call_ids.len();
        if calls > 0 && e.call_names.len() == calls && e.call_args.len() == calls {
            let mut k: usize = 0;
            while k < calls
                invariant calls == e.call_ids.len(), calls == e.call_names.len(), calls == e.call_args.len(),
                decreases calls - k,
            {
                if !*first {
                    b.push_str(",");
                }
                *first = false;
                b.push_str("{\"type\":\"function_call\",\"call_id\":");
                push_json_string(b, &e.call_ids[k]);
                b.push_str(",\"name\":");
                push_json_string(b, &e.call_names[k]);
                b.push_str(",\"arguments\":");
                push_json_string(b, &seen_text(args_or_empty(&e.call_args[k]), old));
                b.push_str("}");
                k = k + 1;
            }
        }
    } else if urls.len() > 0 {
        if !*first {
            b.push_str(",");
        }
        *first = false;
        b.push_str("{\"type\":\"message\",\"role\":\"user\",\"content\":[{\"type\":\"input_text\",\"text\":");
        push_json_string(b, &e.content);
        b.push_str("}");
        let n = urls.len();
        let mut k: usize = 0;
        while k < n
            invariant n == urls.len(),
            decreases n - k,
        {
            b.push_str(",{\"type\":\"input_image\",\"detail\":\"high\",\"image_url\":");
            push_json_string(b, &urls[k]);
            b.push_str("}");
            k = k + 1;
        }
        b.push_str("]}");
    } else if e.content.len() > 0 {
        if !*first {
            b.push_str(",");
        }
        *first = false;
        push_input_text(b, "user", &e.content);
    }
}

fn responses_body(input: &Input, pics: &(usize, Vec<String>)) -> String {
    let none: Vec<String> = Vec::new();
    let mut b = String::new();
    b.push_str("{\"model\":");
    let model = input.model.as_str();
    push_json_string(&mut b, if model.len() == 0 || model == "codex" { CODEX_MODEL } else { model });
    b.push_str(",\"prompt_cache_key\":");
    push_json_string(&mut b, &prefix_key(input));
    b.push_str(",\"reasoning\":{\"effort\":");
    push_json_string(&mut b, CODEX_EFFORT);
    b.push_str("},\"store\":false,\"stream\":true,\"include\":[],\"stream_options\":{\"include_obfuscation\":false}");
    b.push_str(",\"max_output_tokens\":");
    let wanted = bounded_tokens(input.max_tokens);
    push_count(&mut b, if wanted > CODEX_OUTPUT_TOKENS { CODEX_OUTPUT_TOKENS } else { wanted });
    // One call a reply, as Codex sends it; Seed runs calls one at a time anyway.
    if (input.computer || input.unikon) && !input.compact {
        b.push_str(",\"tool_choice\":\"auto\",\"parallel_tool_calls\":false,\"tools\":[");
        if input.computer {
            push_function_tool(&mut b, "bash", BASH_DESCRIPTION, "{\"command\":{\"type\":\"string\"}}", "\"command\"");
        }
        if input.unikon {
            if input.computer {
                b.push_str(",");
            }
            push_function_tool(&mut b, "unikon", UNIKON_DESCRIPTION, "{\"tool\":{\"type\":\"string\"},\"arguments\":{\"type\":\"object\"},\"jq\":{\"type\":\"string\"}}", "\"tool\"");
        }
        b.push_str("]");
    }
    // The instructions go as the first input item, a developer message, as Codex sends them: measured 29 Nov,
    // gpt-6.2-sol never cached an instructions field, and cached a developer message's prefix from the second step on.
    b.push_str(",\"input\":[");
    let mut instructions = input.soul.clone();
    instructions.push_str(CODEX_BOUND);
    push_input_text(&mut b, "developer", &instructions);
    let count = input.history.len();
    let line = seen_line(input);
    let mut first = false;
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(),
        decreases count - j,
    {
        push_responses_entry(&mut b, input, &input.history[j], j, j < line, &mut first, if j == pics.0 { &pics.1 } else { &none });
        j = j + 1;
    }
    if input.compact {
        if !first {
            b.push_str(",");
        }
        push_input_text(&mut b, "user", COMPACT_ASK);
    }
    b.push_str("]}");
    b
}

// Where a server-sent event's data line starts and ends, from `at`: the next line that starts with "data: ".
fn next_data_line(bytes: &[u8], at: usize) -> Option<(usize, usize)> {
    let n = bytes.len();
    let mut i = at;
    while i < n
        invariant n == bytes.len(),
        decreases n - i,
    {
        let mut end = i;
        while end < n && bytes[end] != 10
            invariant n == bytes.len(), i <= end, end <= n,
            decreases n - end,
        {
            end = end + 1;
        }
        if end - i > 6 && bytes[i] == 100 && bytes[i + 1] == 97 && bytes[i + 2] == 116 && bytes[i + 3] == 97 && bytes[i + 4] == 58 && bytes[i + 5] == 32 {
            return Some((i + 6, end));
        }
        if end >= n {
            return None;
        }
        i = end + 1;
    }
    None
}

// An event's type.
fn event_type(bytes: &[u8], at: usize) -> String {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return String::new() };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == "type" {
            return match read_string(bytes, fields[j].1) { Some((s, _)) => s, None => String::new() };
        }
        j = j + 1;
    }
    String::new()
}

// Up to ERROR_KEEP bytes of the event at `at`, to its line's end, as text.
fn event_text(bytes: &[u8], at: usize) -> String {
    let n = bytes.len();
    let mut v: Vec<u8> = Vec::new();
    let mut i = at;
    while i < n && bytes[i] != 10 && v.len() < ERROR_KEEP
        invariant n == bytes.len(),
        decreases n - i,
    {
        if bytes[i] < 128 {
            v.push(bytes[i]);
        }
        i = i + 1;
    }
    text_of(v)
}

// The stream's terminal event as the turn's answer: its output's text and calls, its usage, and the stop. None when the
// stream holds no terminal event this module can read.
fn responses_reply(body: &str) -> Option<Answer> {
    let bytes = body.as_bytes();
    let n = bytes.len();
    let mut at: usize = 0;
    let mut last: Option<(usize, String)> = None;
    while at < n
        invariant n == bytes.len(),
        decreases n - at,
    {
        match next_data_line(bytes, at) {
            Some((start, end)) => {
                let kind = event_type(bytes, start);
                let k = kind.as_str();
                if k == "response.completed" || k == "response.incomplete" || k == "response.failed" || k == "error" {
                    last = Some((start, kind));
                }
                at = if end < n && end + 1 > at { end + 1 } else { n };
            }
            None => at = n,
        }
    }
    let (start, kind) = match last { Some(l) => l, None => return None };
    let event = match object_fields(bytes, start) { Some(f) => f, None => return None };
    let mut answer = empty_answer();
    if kind.as_str() == "error" {
        answer.stop.push_str("codex_failed");
        answer.text = event_text(bytes, start);
        return Some(answer);
    }
    let count = event.len();
    let mut j: usize = 0;
    while j < count
        invariant count == event.len(),
        decreases count - j,
    {
        if event[j].0.as_str() == "response" {
            if !read_response(bytes, event[j].1, &mut answer) {
                return None;
            }
        }
        j = j + 1;
    }
    if kind.as_str() == "response.failed" {
        answer.stop.push_str("codex_failed");
        if answer.text.len() == 0 {
            answer.text = event_text(bytes, start);
        }
    } else if kind.as_str() == "response.incomplete" {
        // Cut at CODEX_OUTPUT_TOKENS (or by the backend): a call cut short cannot run, so the turn ends, saying why.
        answer.stop.push_str("codex_too_long");
        answer.text = "The model's reply ran past what one reply may hold (about 12,000 characters), so it was cut. Ask again for a smaller step, or for the work in parts.".to_string();
        answer.call_ids = Vec::new();
        answer.call_names = Vec::new();
        answer.call_args = Vec::new();
    } else if answer.call_ids.len() > 0 {
        answer.stop.push_str("tool_use");
    } else {
        answer.stop.push_str("end");
    }
    Some(answer)
}

// The response object: its id, usage and output items.
fn read_response(bytes: &[u8], at: usize, answer: &mut Answer) -> bool {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return false };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let vat = fields[j].1;
        if key == "id" {
            match read_string(bytes, vat) { Some((s, _)) => answer.message = s, None => {} }
        } else if key == "usage" {
            match object_fields(bytes, vat) {
                Some(usage) => {
                    let uses = usage.len();
                    let mut u: usize = 0;
                    while u < uses
                        invariant uses == usage.len(),
                        decreases uses - u,
                    {
                        let name = usage[u].0.as_str();
                        if name == "input_tokens" {
                            answer.tokens_in = read_count(bytes, usage[u].1) as i64;
                        } else if name == "output_tokens" {
                            answer.tokens_out = read_count(bytes, usage[u].1) as i64;
                        } else if name == "input_tokens_details" {
                            answer.tokens_cached = cached_of(bytes, usage[u].1);
                        }
                        u = u + 1;
                    }
                }
                None => {}
            }
        } else if key == "output" {
            let items = match array_items(bytes, vat) { Some(items) => items, None => return false };
            let many = items.len();
            let mut k: usize = 0;
            while k < many
                invariant many == items.len(),
                decreases many - k,
            {
                if !read_output_item(bytes, items[k].0, answer) {
                    return false;
                }
                k = k + 1;
            }
        } else if key == "error" {
            match object_fields(bytes, vat) {
                Some(error) => {
                    let parts = error.len();
                    let mut p: usize = 0;
                    while p < parts
                        invariant parts == error.len(),
                        decreases parts - p,
                    {
                        if error[p].0.as_str() == "message" {
                            match read_string(bytes, error[p].1) { Some((s, _)) => answer.text = cut_at_ascii(&s, ERROR_KEEP), None => {} }
                        }
                        p = p + 1;
                    }
                }
                None => {}
            }
        }
        j = j + 1;
    }
    true
}

// One output item: a message's output_text goes into the answer's text, a function_call into its calls; a reasoning
// item and any other kind are passed over.
fn read_output_item(bytes: &[u8], at: usize, answer: &mut Answer) -> bool {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return false };
    let mut kind = String::new();
    let mut id = String::new();
    let mut name = String::new();
    let mut args = String::new();
    let mut content: Option<usize> = None;
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        let key = fields[j].0.as_str();
        let vat = fields[j].1;
        if key == "type" {
            match read_string(bytes, vat) { Some((s, _)) => kind = s, None => return false }
        } else if key == "call_id" {
            match read_string(bytes, vat) { Some((s, _)) => id = s, None => return false }
        } else if key == "name" {
            match read_string(bytes, vat) { Some((s, _)) => name = s, None => return false }
        } else if key == "arguments" {
            match read_string(bytes, vat) { Some((s, _)) => args = s, None => return false }
        } else if key == "content" {
            content = Some(vat);
        }
        j = j + 1;
    }
    if kind.as_str() == "function_call" {
        if id.len() == 0 || name.len() == 0 {
            return false;
        }
        answer.call_ids.push(id);
        answer.call_names.push(name);
        answer.call_args.push(args);
    } else if kind.as_str() == "message" {
        let cat = match content { Some(c) => c, None => return true };
        let parts = match array_items(bytes, cat) { Some(items) => items, None => return false };
        let many = parts.len();
        let mut k: usize = 0;
        while k < many
            invariant many == parts.len(),
            decreases many - k,
        {
            let part = match object_fields(bytes, parts[k].0) { Some(f) => f, None => return false };
            let mut text: Option<String> = None;
            let mut is_text = false;
            let pn = part.len();
            let mut p: usize = 0;
            while p < pn
                invariant pn == part.len(),
                decreases pn - p,
            {
                let pk = part[p].0.as_str();
                if pk == "type" {
                    match read_string(bytes, part[p].1) { Some((s, _)) => is_text = s.as_str() == "output_text", None => {} }
                } else if pk == "text" {
                    match read_string(bytes, part[p].1) { Some((s, _)) => text = Some(s), None => {} }
                }
                p = p + 1;
            }
            if is_text {
                match text {
                    Some(t) => {
                        if answer.text.len() > 0 {
                            answer.text.push_str("\n\n");
                        }
                        answer.text.push_str(&t);
                    }
                    None => {}
                }
            }
            k = k + 1;
        }
    }
    true
}

// The history as the session keeps it after this step: what the model will be shown again in later rounds, each tool
// result and call input cut to CODEX_SEEN_KEEP bytes (a read one is never shown whole again), the rest as it was.
fn kept_history(input: &Input) -> Vec<Answer_kept_item> {
    let mut kept: Vec<Answer_kept_item> = Vec::new();
    let count = input.history.len();
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(),
        decreases count - j,
    {
        let e = &input.history[j];
        let tool = e.role.as_str() == "tool";
        let mut args: Vec<String> = Vec::new();
        let calls = e.call_args.len();
        let mut k: usize = 0;
        while k < calls
            invariant calls == e.call_args.len(),
            decreases calls - k,
        {
            args.push(seen_text(&e.call_args[k], true));
            k = k + 1;
        }
        kept.push(Answer_kept_item {
            role: e.role.clone(),
            content: if tool { seen_text(&e.content, true) } else { e.content.clone() },
            call_id: e.call_id.clone(),
            call_ids: e.call_ids.clone(),
            call_names: e.call_names.clone(),
            call_args: args,
        });
        j = j + 1;
    }
    kept
}

// Where the newest model message is: the entries before it are ones Codex has already read.
fn seen_line(input: &Input) -> usize {
    let count = input.history.len();
    let mut line: usize = 0;
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(), line <= j,
        decreases count - j,
    {
        if input.history[j].role.as_str() == "assistant" {
            line = j;
        }
        j = j + 1;
    }
    line
}

// Text Codex has already read, cut to CODEX_SEEN_KEEP bytes.
fn seen_text(text: &str, seen: bool) -> String {
    if seen && text.len() > CODEX_SEEN_KEEP {
        let mut s = cut_at_ascii(text, CODEX_SEEN_KEEP);
        s.push_str(OLD_RESULT_NOTE);
        s
    } else {
        text.to_string()
    }
}

// ---- Pictures
//
// A person sends a picture with a message: the page puts it in the app as a Picture record (V2's upload route) and
// adds a line `[picture <record id>]` to the message, so the history holds the record's id and never its bytes or an
// address. Each step the model sees the pictures of the latest message the person sent: this module asks UniKon, through
// the unikon door as the owner, for each one's address (signed for one to two weeks; a step's address is never stored),
// and sends that address as an image, which the provider fetches itself. A picture in an earlier message stays its line:
// the model saw it then and said what it saw. At most PICTURES_AT_MOST a message, each one costing a connector call a
// step (about 0.5 s) and up to about 1,500 input tokens.
const SEED_APP: &'static str = "a29uu3cl6038";
const PICTURES_AT_MOST: usize = 4;
const PICTURE_ID_MOST: usize = 64;

// The latest person's entry, and the addresses of the pictures it names (history's length and none when there are none).
fn pictures_now(input: &Input) -> (usize, Vec<String>) {
    let count = input.history.len();
    let mut at = count;
    let mut j: usize = 0;
    while j < count
        invariant count == input.history.len(),
        decreases count - j,
    {
        if input.history[j].role.as_str() == "user" {
            at = j;
        }
        j = j + 1;
    }
    let mut urls: Vec<String> = Vec::new();
    // A summary step sends no pictures: what it summarizes is the words.
    if at < count && !input.compact {
        let ids = picture_ids(input.history[at].content.as_bytes());
        let n = ids.len();
        let mut k: usize = 0;
        while k < n
            invariant n == ids.len(),
            decreases n - k,
        {
            match picture_url(&ids[k]) { Some(url) => urls.push(url), None => {} }
            k = k + 1;
        }
    }
    (at, urls)
}

fn is_id_byte(c: u8) -> bool {
    (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 45 || c == 95
}

// The record ids of the `[picture <id>]` marks in a message, at most PICTURES_AT_MOST.
fn picture_ids(bytes: &[u8]) -> Vec<String> {
    let mark: &[u8] = b"[picture ";
    let m = mark.len();
    let n = bytes.len();
    let mut ids: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < n && ids.len() < PICTURES_AT_MOST
        invariant n == bytes.len(), m == mark.len(),
        decreases n - i,
    {
        let mut same = n - i > m;
        let mut k: usize = 0;
        while same && k < m
            invariant n == bytes.len(), m == mark.len(), same ==> n - i > m, k <= m, i < n,
            decreases m - k,
        {
            if bytes[i + k] != mark[k] {
                same = false;
            }
            k = k + 1;
        }
        if same {
            let start = i + m;
            let mut end = start;
            while end < n && is_id_byte(bytes[end])
                invariant n == bytes.len(), start <= end,
                decreases n - end,
            {
                end = end + 1;
            }
            if end < n && bytes[end] == 93 && end > start && end - start <= PICTURE_ID_MOST {
                let mut v: Vec<u8> = Vec::new();
                let mut c = start;
                while c < end
                    invariant n == bytes.len(), start <= c, c <= end, end < n,
                    decreases end - c,
                {
                    v.push(bytes[c]);
                    c = c + 1;
                }
                ids.push(text_of(v));
            }
        }
        i = i + 1;
    }
    ids
}

// A Picture record's address, as UniKon answers it to inspect_app (`files`, by record id), or None.
fn picture_url(id: &str) -> Option<String> {
    let mut b = String::from("{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"inspect_app\",\"arguments\":{\"app\":");
    push_json_string(&mut b, SEED_APP);
    b.push_str(",\"thing\":\"picture\",\"id\":");
    push_json_string(&mut b, id);
    b.push_str("}}}");
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    headers.push(("accept".to_string(), "application/json, text/event-stream".to_string()));
    headers.push(("mcp-protocol-version".to_string(), "2025-06-18".to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::unikon, method: DoorMethod::Post, path: "mcp".to_string(), headers, body: b.into_bytes(),
    });
    let raw = match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body } = heard;
            if status < 200 || status > 299 {
                return None;
            }
            text_of(body)
        }
        _ => return None,
    };
    let bytes = raw.as_bytes();
    let n = bytes.len();
    let mut at = skip_ws(bytes, 0);
    if at >= n || bytes[at] != 123 {
        // An event stream: its last data line holds the message.
        let mut found: Option<usize> = None;
        let mut from: usize = 0;
        while from < n
            invariant n == bytes.len(),
            decreases n - from,
        {
            match next_data_line(bytes, from) {
                Some((start, end)) => {
                    found = Some(start);
                    from = if end < n && end + 1 > from { end + 1 } else { n };
                }
                None => from = n,
            }
        }
        at = match found { Some(f) => f, None => return None };
    }
    let result = match field_at(bytes, at, "result") { Some(r) => r, None => return None };
    let content = match field_at(bytes, result, "content") { Some(c) => c, None => return None };
    let items = match array_items(bytes, content) { Some(items) => items, None => return None };
    let many = items.len();
    let mut k: usize = 0;
    while k < many
        invariant many == items.len(),
        decreases many - k,
    {
        match field_at(bytes, items[k].0, "text") {
            Some(t) => match read_string(bytes, t) {
                Some((text, _)) => {
                    let inner = text.as_bytes();
                    // A deleted picture (Gone) is not shown to the model.
                    let attached = match field_at(inner, skip_ws(inner, 0), "record") {
                        Some(r) => match field_at(inner, r, "place") {
                            Some(p) => match read_string(inner, p) { Some((place, _)) => place.as_str() == "attached", None => false },
                            None => false,
                        },
                        None => false,
                    };
                    if !attached {
                        return None;
                    }
                    match field_at(inner, skip_ws(inner, 0), "files") {
                        Some(files) => match field_at(inner, files, id) {
                            Some(u) => match read_string(inner, u) {
                                Some((url, _)) => {
                                    let ub = url.as_bytes();
                                    if ub.len() > 8 && ub[0] == 104 && ub[1] == 116 && ub[2] == 116 && ub[3] == 112 && ub[4] == 115 && ub[5] == 58 && ub[6] == 47 && ub[7] == 47 {
                                        return Some(url);
                                    }
                                }
                                None => {}
                            },
                            None => {}
                        },
                        None => {}
                    }
                }
                None => {}
            },
            None => {}
        }
        k = k + 1;
    }
    None
}

// Where the value of the object's field `name` starts, for the object at `at`.
fn field_at(bytes: &[u8], at: usize, name: &str) -> Option<usize> {
    let fields = match object_fields(bytes, at) { Some(f) => f, None => return None };
    let count = fields.len();
    let mut j: usize = 0;
    while j < count
        invariant count == fields.len(),
        decreases count - j,
    {
        if fields[j].0.as_str() == name {
            return Some(fields[j].1);
        }
        j = j + 1;
    }
    None
}

// ---- JSON text, written and read over bytes. Every loop walks an index forward toward the end of its bytes, so each
// one ends; an index that would not move forward ends the read as unreadable. The bytes are the door's, already bounded.

fn digit_text(d: u64) -> &'static str {
    match d {
        0 => "0", 1 => "1", 2 => "2", 3 => "3", 4 => "4", 5 => "5", 6 => "6", 7 => "7", 8 => "8", 9 => "9",
        10 => "a", 11 => "b", 12 => "c", 13 => "d", 14 => "e", 15 => "f",
        _ => "0",
    }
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

fn read_count(bytes: &[u8], at: usize) -> u64 {
    let n = bytes.len();
    let mut count: u64 = 0;
    let mut i: usize = at;
    while i < n && bytes[i] >= 48 && bytes[i] <= 57
        invariant n == bytes.len(),
        decreases n - i,
    {
        if count >= 1_000_000_000_000 {
            return 0;
        }
        count = count * 10 + (bytes[i] - 48) as u64;
        i = i + 1;
    }
    count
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
