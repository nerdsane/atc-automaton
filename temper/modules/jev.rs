fn push_slice(out: &mut Vec<u8>, b: &[u8]) {
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == b.len(),
            i <= n,
        decreases n - i,
    {
        out.push(b[i]);
        i = i + 1;
    }
}

fn push_int(out: &mut Vec<u8>, v: i64) {
    if v < 0 || v > 1_000_000_000 {
        out.push(63);
        return;
    }
    let mut digits: Vec<u8> = Vec::new();
    let mut left: i64 = v;
    if left == 0 {
        digits.push(48);
    }
    while left > 0
        invariant
            left >= 0,
        decreases left,
    {
        digits.push(b'0' + ((left % 10) as u8));
        left = left / 10;
    }
    let mut k: usize = digits.len();
    while k > 0
        invariant
            k <= digits.len(),
        decreases k,
    {
        k = k - 1;
        out.push(digits[k]);
    }
}

fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == a.len(),
            n == b.len(),
            i <= n,
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

fn find_in(b: &Vec<u8>, pat: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(at) ==> at + pat.len() <= b.len(),
{
    let to = b.len();
    let m = pat.len();
    if m == 0 || to < m {
        return None;
    }
    let mut i: usize = 0;
    while i < to && to - i >= m
        invariant
            to == b.len(),
            m == pat.len(),
            m >= 1,
        decreases to - i,
    {
        let mut k: usize = 0;
        let mut same = true;
        while k < m && same
            invariant
                to == b.len(),
                m == pat.len(),
                i < to,
                to - i >= m,
                k <= m,
            decreases m - k,
        {
            if b[i + k] != pat[k] {
                same = false;
            }
            k = k + 1;
        }
        if same {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

fn read_word(b: &Vec<u8>, start: usize) -> Vec<u8> {
    let n = b.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = start;
    let mut done = false;
    while i < n && !done
        invariant
            n == b.len(),
        decreases n - i,
    {
        let c = b[i];
        if c == 34 || out.len() >= 16 {
            done = true;
        } else {
            out.push(c);
        }
        i = i + 1;
    }
    out
}

fn per_mille(b: &Vec<u8>, start: usize) -> (r: i64)
    ensures
        0 <= r <= 1000,
{
    let n = b.len();
    let mut i: usize = start;
    let mut whole: i64 = 0;
    let mut frac: i64 = 0;
    let mut places: i64 = 0;
    let mut dot = false;
    let mut done = false;
    while i < n && !done
        invariant
            n == b.len(),
            0 <= whole <= 9,
            0 <= frac <= 999,
            0 <= places <= 3,
        decreases n - i,
    {
        let c = b[i];
        if c >= 48 && c <= 57 {
            let d = (c - 48) as i64;
            if !dot {
                whole = d;
            } else if places < 3 {
                frac = frac * 10 + d;
                places = places + 1;
                if frac > 999 {
                    frac = 999;
                }
            }
        } else if c == 46 {
            dot = true;
        } else {
            done = true;
        }
        i = i + 1;
    }
    while places < 3
        invariant
            0 <= frac <= 999,
            0 <= places <= 3,
        decreases 3 - places,
    {
        frac = frac * 10;
        if frac > 999 {
            frac = 999;
        }
        places = places + 1;
    }
    if whole >= 1 {
        1000
    } else {
        frac
    }
}

pub fn call(input: Input) -> (answer: Option<Answer>)
    ensures
        answer matches Some(a) ==> (a.ok ==> 0 <= a.choice <= 2 && 0 <= a.lead <= 1000),
{
    let mut body: Vec<u8> = Vec::new();
    push_slice(&mut body, "{\"model\":\"jev-1.13.0\",\"state\":\"Sydney Kingsford Smith terminal picture from the live 15 s ADS-B sweep. Airborne within 100 nm: ".as_bytes());
    push_int(&mut body, input.in_range);
    push_slice(&mut body, ". On the scope (48 closest): ".as_bytes());
    push_int(&mut body, input.shown);
    push_slice(&mut body, ". Emergency squawks 7700, 7600 or 7500: ".as_bytes());
    push_int(&mut body, input.squawks);
    push_slice(&mut body, ". Proximity conflict pairs under 5 nm and 1,000 ft: ".as_bytes());
    push_int(&mut body, input.conflicts);
    push_slice(&mut body, ". Aircraft below 5,000 ft: ".as_bytes());
    push_int(&mut body, input.low);
    if input.runway != 0 {
        push_slice(&mut body, ". Crossing runways 34L and 07/25: occupied".as_bytes());
    } else {
        push_slice(&mut body, ". Crossing runways 34L and 07/25: free".as_bytes());
    }
    if input.emergency {
        push_slice(&mut body, ". A sector emergency is active.".as_bytes());
    } else {
        push_slice(&mut body, ". No sector emergency.".as_bytes());
    }
    push_slice(&mut body, "\",\"questions\":{\"q0\":{\"type\":\"choice\",\"instructions\":\"Triage this Sydney air traffic picture for four controller agents (Approach, Tower, Departure, Flow). Should the controllers act now?\",\"criteria\":{\"quiet\":\"Little traffic and nothing needs a controller.\",\"watch\":\"Normal traffic; controllers keep monitoring.\",\"escalate\":\"Controllers should act now: an emergency squawk or active emergency, a proximity conflict, or busy low traffic near the crossing runways.\"}}}}".as_bytes());
    let mut headers: Vec<(String, String)> = Vec::new();
    let mut name = String::new();
    name.push_str("content-type");
    let mut value = String::new();
    value.push_str("application/json");
    headers.push((name, value));
    let mut path = String::new();
    path.push_str("systemone");
    let reply = door_call(DoorRequest { destination: DoorDestination::jev, method: DoorMethod::Post, path, headers, body });
    let (status, heard) = match reply {
        DoorReply::Answered(answered) => {
            let DoorAnswer { status, headers: _, body } = answered;
            (status, body)
        }
        DoorReply::Failed(status) => (status, Vec::new()),
        DoorReply::Refused => (0, Vec::new()),
        DoorReply::Unknown => (0, Vec::new()),
        DoorReply::TooLarge(_) => (0, Vec::new()),
    };
    let shown_status: i64 = if status > 999 { 999 } else { status as i64 };
    if status != 200 {
        return Some(Answer { ok: false, choice: -1, lead: 0, status: shown_status });
    }
    let choice_key = "\"choice\":\"".as_bytes();
    let word = match find_in(&heard, choice_key) {
        Some(at) => read_word(&heard, at + choice_key.len()),
        None => return Some(Answer { ok: false, choice: -1, lead: 0, status: shown_status }),
    };
    let choice: i64 = if same_bytes(word.as_slice(), "escalate".as_bytes()) {
        2
    } else if same_bytes(word.as_slice(), "watch".as_bytes()) {
        1
    } else if same_bytes(word.as_slice(), "quiet".as_bytes()) {
        0
    } else {
        return Some(Answer { ok: false, choice: -1, lead: 0, status: shown_status });
    };
    let lead_key = "\"confidence\":".as_bytes();
    let lead: i64 = match find_in(&heard, lead_key) {
        Some(at) => per_mille(&heard, at + lead_key.len()),
        None => 0,
    };
    Some(Answer { ok: true, choice, lead, status: shown_status })
}
