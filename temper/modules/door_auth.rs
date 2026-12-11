// door_auth does one thing: it signs a call to ChatGPT's Codex backend with the person's ChatGPT sign-in, at send time,
// the one place the sign-in's value is handed (S-DOOR-10). It is the chatgpt door's middleware. Its one parameter:
//   login   which key holds the sign-in: Codex's auth.json, {"tokens": {"access_token": .., "account_id": .., ..}, ..}
// The access token goes in Authorization as "Bearer <token>" and the account id in chatgpt-account-id, the two headers
// the backend reads. Nothing else of the sign-in leaves this module, and nothing of it reaches the calling module or a
// record. A sign-in it cannot read signs nothing, so the call is refused unsent.

fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant n == a.len(), n == b.len(), i <= n,
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

fn find_secret(secrets: &Vec<(String, Vec<u8>)>, key_name: &String) -> Option<Vec<u8>> {
    let n = secrets.len();
    let mut j: usize = 0;
    while j < n
        invariant n == secrets.len(), j <= n,
        decreases n - j,
    {
        if same_bytes(secrets[j].0.as_bytes(), key_name.as_bytes()) {
            return Some(secrets[j].1.clone());
        }
        j = j + 1;
    }
    None
}

fn bytes_match_at(t: &Vec<u8>, at: usize, pat: &[u8]) -> bool {
    let m = pat.len();
    if at > t.len() || t.len() - at < m {
        return false;
    }
    let mut k: usize = 0;
    while k < m
        invariant m == pat.len(), at + m <= t.len(), k <= m,
        decreases m - k,
    {
        if t[at + k] != pat[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

// The string value of the first `"<name>"` field in `t`: after the name, spaces and a colon, a quoted run of bytes with
// no backslash (a token or an id never holds one). None when there is no such field.
fn string_field(t: &Vec<u8>, name: &[u8]) -> Option<String> {
    let n = t.len();
    let m = name.len();
    if m == 0 || m > n {
        return None;
    }
    let mut i: usize = 0;
    let mut hit = false;
    let mut at: usize = 0;
    while i <= n - m && !hit
        invariant n == t.len(), m == name.len(), 1 <= m <= n, i <= n - m + 1,
        decreases (n - m + 1) - i,
    {
        if bytes_match_at(t, i, name) {
            hit = true;
            at = i + m;
        }
        i = i + 1;
    }
    if !hit {
        return None;
    }
    while at < n && (t[at] == 32 || t[at] == 9 || t[at] == 10 || t[at] == 13 || t[at] == 58)
        invariant n == t.len(),
        decreases n - at,
    {
        at = at + 1;
    }
    if at >= n || t[at] != 34 {
        return None;
    }
    at = at + 1;
    let start = at;
    while at < n && t[at] != 34
        invariant n == t.len(), start <= at,
        decreases n - at,
    {
        if t[at] == 92 || t[at] < 32 {
            return None;
        }
        at = at + 1;
    }
    if at >= n || at == start {
        return None;
    }
    let mut v: Vec<u8> = Vec::new();
    let mut k: usize = start;
    while k < at
        invariant n == t.len(), start <= k, k <= at, at < n,
        decreases at - k,
    {
        v.push(t[k]);
        k = k + 1;
    }
    match String::from_utf8(v) {
        Ok(s) => Some(s),
        Err(_) => None,
    }
}

pub fn call(input: Input) -> (answer: Option<Answer>) {
    let Input { request, params, secrets, now: _, random: _ } = input;
    let mut login: Option<String> = None;
    let pn = params.len();
    let mut at: usize = 0;
    while at < pn
        invariant pn == params.len(), at <= pn,
        decreases pn - at,
    {
        if same_bytes(params[at].0.as_bytes(), b"login") {
            login = Some(params[at].1.clone());
        }
        at = at + 1;
    }
    let login = match login { Some(s) => s, None => return None };
    let signin = match find_secret(&secrets, &login) { Some(s) => s, None => return None };
    let token = match string_field(&signin, b"\"access_token\"") { Some(s) => s, None => return None };
    let account = match string_field(&signin, b"\"account_id\"") { Some(s) => s, None => return None };

    let Input_request { method, path, headers, body } = request;
    let mut sent: Vec<Answer_headers_item> = Vec::new();
    let hn = headers.len();
    let mut hi: usize = 0;
    while hi < hn
        invariant hn == headers.len(), hi <= hn,
        decreases hn - hi,
    {
        sent.push(Answer_headers_item { name: headers[hi].name.clone(), value: headers[hi].value.clone() });
        hi = hi + 1;
    }
    let mut bearer = String::from("Bearer ");
    bearer.push_str(token.as_str());
    sent.push(Answer_headers_item { name: "authorization".to_string(), value: bearer });
    sent.push(Answer_headers_item { name: "chatgpt-account-id".to_string(), value: account });
    Some(Answer { method, path, headers: sent, body })
}
