pub struct Cand {
    pub name: String,
    pub d2: i64,
    pub x: i64,
    pub y: i64,
    pub alt: i64,
    pub vx: i64,
    pub vy: i64,
    pub rate: i64,
    pub squawk: i64,
    pub gs: i64,
    pub trk: i64,
}

pub open spec fn cand_ok(c: Cand) -> bool {
    -400_000_000 <= c.x <= 400_000_000 && -400_000_000 <= c.y <= 400_000_000
        && -1_500_000 <= c.vx <= 1_500_000 && -1_500_000 <= c.vy <= 1_500_000
        && -2000 <= c.alt <= 99_000 && -30_000 <= c.rate <= 30_000
        && 0 <= c.gs <= 1_500_000 && 0 <= c.trk < 360 && 0 <= c.d2
}

pub open spec fn plane_ok(p: Answer_planes_value) -> bool {
    -400_000_000 <= p.x <= 400_000_000 && -400_000_000 <= p.y <= 400_000_000
        && -1_500_000 <= p.vx <= 1_500_000 && -1_500_000 <= p.vy <= 1_500_000
        && -2000 <= p.alt <= 99_000 && -30_000 <= p.rate <= 30_000
        && 0 <= p.gs <= 1_500_000 && 0 <= p.trk < 360
}

proof fn lemma_sq8(d: int)
    requires
        -800_000_000 <= d <= 800_000_000,
    ensures
        0 <= d * d <= 640_000_000_000_000_000,
{
    assert(0 <= d * d <= 640_000_000_000_000_000) by (nonlinear_arith)
        requires -800_000_000 <= d <= 800_000_000;
}

proof fn lemma_sv(s: int, n: int)
    requires
        0 <= s <= 1_500_000,
        -10000 <= n <= 10000,
    ensures
        -15_000_000_000 <= s * n <= 15_000_000_000,
{
    assert(-15_000_000_000 <= s * n <= 15_000_000_000) by (nonlinear_arith)
        requires 0 <= s <= 1_500_000, -10000 <= n <= 10000;
}

fn find_in(b: &Vec<u8>, from: usize, to: usize, pat: &[u8]) -> (r: Option<usize>)
    requires
        to <= b.len(),
    ensures
        r matches Some(at) ==> at + pat.len() <= to,
{
    let m = pat.len();
    if m == 0 || from >= to || to - from < m {
        return None;
    }
    let mut i: usize = from;
    while i < to && to - i >= m
        invariant
            to <= b.len(),
            m == pat.len(),
            m >= 1,
            from <= i,
        decreases to - i,
    {
        let mut k: usize = 0;
        let mut same = true;
        while k < m && same
            invariant
                to <= b.len(),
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

fn parse_num(b: &Vec<u8>, start: usize, to: usize, decimals: u64) -> (r: Option<i64>)
    requires
        to <= b.len(),
        decimals <= 6,
    ensures
        r matches Some(v) ==> -1_000_000_000_000 <= v <= 1_000_000_000_000,
{
    if start >= to {
        return None;
    }
    let mut i: usize = start;
    while i < to && b[i] == 32
        invariant
            to <= b.len(),
        decreases to - i,
    {
        i = i + 1;
    }
    if i >= to {
        return None;
    }
    let mut neg = false;
    if b[i] == 45 {
        neg = true;
        i = i + 1;
    }
    let mut v: i64 = 0;
    let mut any = false;
    let mut dot = false;
    let mut frac: u64 = 0;
    let mut done = false;
    while i < to && !done
        invariant
            to <= b.len(),
            0 <= v <= 1_000_000_000_000,
            frac <= decimals,
            decimals <= 6,
        decreases to - i,
    {
        let c = b[i];
        if c >= 48 && c <= 57 {
            any = true;
            if !dot || frac < decimals {
                if v > 99_999_999_999 {
                    return None;
                }
                v = v * 10 + ((c - 48) as i64);
                if dot {
                    frac = frac + 1;
                }
            }
        } else if c == 46 && !dot {
            dot = true;
        } else {
            done = true;
        }
        i = i + 1;
    }
    if !any {
        return None;
    }
    while frac < decimals
        invariant
            0 <= v <= 1_000_000_000_000,
            frac <= decimals,
        decreases decimals - frac,
    {
        if v > 99_999_999_999 {
            return None;
        }
        v = v * 10;
        frac = frac + 1;
    }
    if neg {
        Some(0 - v)
    } else {
        Some(v)
    }
}

fn read_text(b: &Vec<u8>, start: usize, to: usize) -> (r: Vec<u8>)
    requires
        to <= b.len(),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = start;
    let mut done = false;
    while i < to && !done
        invariant
            to <= b.len(),
        decreases to - i,
    {
        let c = b[i];
        if c == 34 || out.len() >= 16 {
            done = true;
        } else if c != 32 {
            out.push(c);
        }
        i = i + 1;
    }
    out
}

fn obj_end(b: &Vec<u8>, start: usize) -> (r: usize)
    requires
        start < b.len(),
    ensures
        start < r <= b.len(),
{
    let n = b.len();
    let mut i: usize = start;
    let mut depth: u64 = 0;
    let mut in_str = false;
    let mut esc = false;
    while i < n
        invariant
            n == b.len(),
            start <= i <= n,
            depth <= 1_000_000,
        decreases n - i,
    {
        let c = b[i];
        if in_str {
            if esc {
                esc = false;
            } else if c == 92 {
                esc = true;
            } else if c == 34 {
                in_str = false;
            }
        } else if c == 34 {
            in_str = true;
        } else if c == 123 {
            if depth < 1_000_000 {
                depth = depth + 1;
            }
        } else if c == 125 {
            if depth <= 1 {
                return i + 1;
            }
            depth = depth - 1;
        }
        i = i + 1;
    }
    n
}

fn field_num(b: &Vec<u8>, s: usize, e: usize, key: &[u8], decimals: u64) -> (r: Option<i64>)
    requires
        e <= b.len(),
        decimals <= 6,
    ensures
        r matches Some(v) ==> -1_000_000_000_000 <= v <= 1_000_000_000_000,
{
    match find_in(b, s, e, key) {
        Some(at) => parse_num(b, at + key.len(), e, decimals),
        None => None,
    }
}

fn aircraft(b: &Vec<u8>, s: usize, e: usize) -> (r: Option<Cand>)
    requires
        e <= b.len(),
    ensures
        r matches Some(c) ==> cand_ok(c),
{
    let lat = match field_num(b, s, e, "\"lat\":".as_bytes(), 6) { Some(v) => v, None => return None };
    let lon = match field_num(b, s, e, "\"lon\":".as_bytes(), 6) { Some(v) => v, None => return None };
    let alt = match field_num(b, s, e, "\"alt_baro\":".as_bytes(), 0) { Some(v) => v, None => return None };
    let gs_d = match field_num(b, s, e, "\"gs\":".as_bytes(), 1) { Some(v) => v, None => return None };
    let trk0 = match field_num(b, s, e, "\"track\":".as_bytes(), 0) { Some(v) => v, None => return None };
    let rate = match field_num(b, s, e, "\"baro_rate\":".as_bytes(), 0) {
        Some(v) => v,
        None => match field_num(b, s, e, "\"geom_rate\":".as_bytes(), 0) { Some(v) => v, None => 0 },
    };
    let sq_key = "\"squawk\":\"".as_bytes();
    let squawk = match find_in(b, s, e, sq_key) {
        Some(at) => match parse_num(b, at + sq_key.len(), e, 0) { Some(v) => v, None => 0 },
        None => 0,
    };
    let dlat = lat + 33_946_100;
    let dlon = lon - 151_177_200;
    if dlat < -1_800_000 || dlat > 1_800_000 || dlon < -2_200_000 || dlon > 2_200_000 {
        return None;
    }
    if alt < -2000 || alt > 99_000 || rate < -30_000 || rate > 30_000 || gs_d < 0 || gs_d > 15_000 || trk0 < 0 || trk0 > 360 {
        return None;
    }
    let trk: i64 = if trk0 == 360 { 0 } else { trk0 };
    let y: i64 = dlat * 216;
    let x: i64 = (dlon * 179_172) / 1000;
    if x < -400_000_000 || x > 400_000_000 || y < -400_000_000 || y > 400_000_000 {
        return None;
    }
    let gs: i64 = gs_d * 100;
    let sn = sin_e4(trk);
    let cs = cos_e4(trk);
    proof {
        lemma_sv(gs as int, sn as int);
        lemma_sv(gs as int, cs as int);
    }
    let vx: i64 = (gs * sn) / 10000;
    let vy: i64 = (gs * cs) / 10000;
    if vx < -1_500_000 || vx > 1_500_000 || vy < -1_500_000 || vy > 1_500_000 {
        return None;
    }
    proof {
        lemma_sq8(x as int);
        lemma_sq8(y as int);
    }
    let d2: i64 = x * x + y * y;
    let fl_key = "\"flight\":\"".as_bytes();
    let hex_key = "\"hex\":\"".as_bytes();
    let mut name_bytes = match find_in(b, s, e, fl_key) {
        Some(at) => read_text(b, at + fl_key.len(), e),
        None => Vec::new(),
    };
    if name_bytes.len() == 0 {
        name_bytes = match find_in(b, s, e, hex_key) {
            Some(at) => read_text(b, at + hex_key.len(), e),
            None => Vec::new(),
        };
    }
    if name_bytes.len() == 0 {
        return None;
    }
    let name = match String::from_utf8(name_bytes) {
        Ok(name) => name,
        Err(_) => return None,
    };
    Some(Cand { name, d2, x, y, alt, vx, vy, rate, squawk, gs, trk })
}
fn q_sin(d: i64) -> (r: i64)
    requires
        0 <= d <= 90,
    ensures
        0 <= r <= 10000,
{
    if d == 0 {
        0
    } else if d == 1 {
        175
    } else if d == 2 {
        349
    } else if d == 3 {
        523
    } else if d == 4 {
        698
    } else if d == 5 {
        872
    } else if d == 6 {
        1045
    } else if d == 7 {
        1219
    } else if d == 8 {
        1392
    } else if d == 9 {
        1564
    } else if d == 10 {
        1736
    } else if d == 11 {
        1908
    } else if d == 12 {
        2079
    } else if d == 13 {
        2250
    } else if d == 14 {
        2419
    } else if d == 15 {
        2588
    } else if d == 16 {
        2756
    } else if d == 17 {
        2924
    } else if d == 18 {
        3090
    } else if d == 19 {
        3256
    } else if d == 20 {
        3420
    } else if d == 21 {
        3584
    } else if d == 22 {
        3746
    } else if d == 23 {
        3907
    } else if d == 24 {
        4067
    } else if d == 25 {
        4226
    } else if d == 26 {
        4384
    } else if d == 27 {
        4540
    } else if d == 28 {
        4695
    } else if d == 29 {
        4848
    } else if d == 30 {
        5000
    } else if d == 31 {
        5150
    } else if d == 32 {
        5299
    } else if d == 33 {
        5446
    } else if d == 34 {
        5592
    } else if d == 35 {
        5736
    } else if d == 36 {
        5878
    } else if d == 37 {
        6018
    } else if d == 38 {
        6157
    } else if d == 39 {
        6293
    } else if d == 40 {
        6428
    } else if d == 41 {
        6561
    } else if d == 42 {
        6691
    } else if d == 43 {
        6820
    } else if d == 44 {
        6947
    } else if d == 45 {
        7071
    } else if d == 46 {
        7193
    } else if d == 47 {
        7314
    } else if d == 48 {
        7431
    } else if d == 49 {
        7547
    } else if d == 50 {
        7660
    } else if d == 51 {
        7771
    } else if d == 52 {
        7880
    } else if d == 53 {
        7986
    } else if d == 54 {
        8090
    } else if d == 55 {
        8192
    } else if d == 56 {
        8290
    } else if d == 57 {
        8387
    } else if d == 58 {
        8480
    } else if d == 59 {
        8572
    } else if d == 60 {
        8660
    } else if d == 61 {
        8746
    } else if d == 62 {
        8829
    } else if d == 63 {
        8910
    } else if d == 64 {
        8988
    } else if d == 65 {
        9063
    } else if d == 66 {
        9135
    } else if d == 67 {
        9205
    } else if d == 68 {
        9272
    } else if d == 69 {
        9336
    } else if d == 70 {
        9397
    } else if d == 71 {
        9455
    } else if d == 72 {
        9511
    } else if d == 73 {
        9563
    } else if d == 74 {
        9613
    } else if d == 75 {
        9659
    } else if d == 76 {
        9703
    } else if d == 77 {
        9744
    } else if d == 78 {
        9781
    } else if d == 79 {
        9816
    } else if d == 80 {
        9848
    } else if d == 81 {
        9877
    } else if d == 82 {
        9903
    } else if d == 83 {
        9925
    } else if d == 84 {
        9945
    } else if d == 85 {
        9962
    } else if d == 86 {
        9976
    } else if d == 87 {
        9986
    } else if d == 88 {
        9994
    } else if d == 89 {
        9998
    } else {
        10000
    }
}

fn sin_e4(d: i64) -> (r: i64)
    requires
        0 <= d < 360,
    ensures
        -10000 <= r <= 10000,
{
    if d <= 90 {
        q_sin(d)
    } else if d <= 180 {
        q_sin(180 - d)
    } else if d <= 270 {
        0 - q_sin(d - 180)
    } else {
        0 - q_sin(360 - d)
    }
}

fn cos_e4(d: i64) -> (r: i64)
    requires
        0 <= d < 360,
    ensures
        -10000 <= r <= 10000,
{
    if d < 270 {
        sin_e4(d + 90)
    } else {
        sin_e4(d - 270)
    }
}

fn parse_picture(b: &Vec<u8>) -> (r: (Option<i64>, Vec<Cand>))
    ensures
        forall|j: int| 0 <= j < r.1.len() ==> cand_ok(r.1@[j]),
        r.1.len() <= 600,
{
    let n = b.len();
    let mut cands: Vec<Cand> = Vec::new();
    let now = field_num(b, 0, n, "\"now\":".as_bytes(), 0);
    let list_key = "\"aircraft\":[".as_bytes();
    let start = match find_in(b, 0, n, list_key) {
        Some(at) => at + list_key.len(),
        None => return (now, cands),
    };
    let mut i: usize = start;
    let mut done = false;
    while i < n && !done && cands.len() < 600
        invariant
            n == b.len(),
            forall|j: int| 0 <= j < cands.len() ==> cand_ok(cands@[j]),
            cands.len() <= 600,
        decreases n - i,
    {
        let c = b[i];
        if c == 93 {
            done = true;
            i = i + 1;
        } else if c == 123 {
            let e = obj_end(b, i);
            match aircraft(b, i, e) {
                Some(one) => cands.push(one),
                None => {}
            }
            i = e;
        } else {
            i = i + 1;
        }
    }
    (now, cands)
}

pub fn call(input: Input) -> (answer: Option<Answer>)
    ensures
        answer matches Some(a) ==> (
            a.planes.len() <= 48
                && (forall|j: int| 0 <= j < a.planes.len() ==> plane_ok(a.planes@[j].1))
                && 0 <= a.squawks <= a.in_range
                && 0 <= a.conflicts
                && (a.ok ==> a.picture_s > 0)
        ),
{
    let path = {
        let mut p = String::new();
        p.push_str("lat/-33.946/lon/151.177/dist/100");
        p
    };
    let none: Vec<(String, String)> = Vec::new();
    let reply = door_call(DoorRequest { destination: DoorDestination::adsb, method: DoorMethod::Get, path, headers: none, body: Vec::new() });
    let body = match reply {
        DoorReply::Answered(heard) => {
            let DoorAnswer { status, headers: _, body } = heard;
            if status != 200 {
                return None;
            }
            body
        }
        DoorReply::Failed(_) => return None,
        DoorReply::Refused => return None,
        DoorReply::Unknown => return None,
        DoorReply::TooLarge(_) => return None,
    };
    let (now, cands) = parse_picture(&body);
    let picture_s: i64 = match now {
        Some(v) => v,
        None => 0,
    };
    let m = cands.len();
    let mut squawks: i64 = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            m == cands.len(),
            m <= 600,
            j <= m,
            0 <= squawks <= j,
        decreases m - j,
    {
        let sq = cands[j].squawk;
        if sq == 7700 || sq == 7600 || sq == 7500 {
            squawks = squawks + 1;
        }
        j = j + 1;
    }
    let mut last_d: i64 = 0;
    let mut last_j: usize = 0;
    let mut first = true;
    let mut planes: Vec<(String, Answer_planes_value)> = Vec::new();
    let mut alts: Vec<(String, i64)> = Vec::new();
    let mut rates: Vec<(String, i64)> = Vec::new();
    let mut squawk_of: Vec<(String, i64)> = Vec::new();
    let mut round: usize = 0;
    while round < 48 && round < m
        invariant
            m == cands.len(),
            m <= 600,
            last_j < m || first,
            planes.len() <= round,
            round <= 48,
            forall|j2: int| 0 <= j2 < m ==> cand_ok(cands@[j2]),
            forall|j2: int| 0 <= j2 < planes.len() ==> plane_ok(planes@[j2].1),
        decreases 48 - round,
    {
        let mut best: usize = m;
        let mut best_d: i64 = 0;
        let mut j: usize = 0;
        while j < m
            invariant
                m == cands.len(),
                j <= m,
                best == m || best < m,
            decreases m - j,
        {
            let after = first || cands[j].d2 > last_d || (cands[j].d2 == last_d && j > last_j);
            if after && (best == m || cands[j].d2 < best_d) {
                best = j;
                best_d = cands[j].d2;
            }
            j = j + 1;
        }
        if best < m {
            last_d = best_d;
            last_j = best;
            first = false;
            let c = &cands[best];
            alts.push((c.name.clone(), c.alt));
            rates.push((c.name.clone(), c.rate));
            squawk_of.push((c.name.clone(), c.squawk));
            planes.push((c.name.clone(), Answer_planes_value {
                x: c.x,
                y: c.y,
                alt: c.alt,
                vx: c.vx,
                vy: c.vy,
                rate: c.rate,
                squawk: c.squawk,
                gs: c.gs,
                trk: c.trk,
            }));
        }
        round = round + 1;
    }
    let shown = planes.len();
    let mut conflicts: i64 = 0;
    let mut a: usize = 0;
    while a < shown
        invariant
            shown == planes.len(),
            a <= shown,
            0 <= conflicts <= 1_000_000,
            forall|j2: int| 0 <= j2 < planes.len() ==> plane_ok(planes@[j2].1),
        decreases shown - a,
    {
        let mut b2: usize = a + 1;
        while b2 < shown
            invariant
                shown == planes.len(),
                a < shown,
                a + 1 <= b2 || b2 >= shown,
                0 <= conflicts <= 1_000_000,
                forall|j2: int| 0 <= j2 < planes.len() ==> plane_ok(planes@[j2].1),
            decreases shown - b2,
        {
            let dx = planes[a].1.x - planes[b2].1.x;
            let dy = planes[a].1.y - planes[b2].1.y;
            let dz = planes[a].1.alt - planes[b2].1.alt;
            proof {
                lemma_sq8(dx as int);
                lemma_sq8(dy as int);
            }
            if dx * dx + dy * dy < 324_000_000_000_000 && dz < 1000 && dz > -1000 && conflicts < 1_000_000 {
                conflicts = conflicts + 1;
            }
            b2 = b2 + 1;
        }
        a = a + 1;
    }
    let in_range: i64 = m as i64;
    let curfew: bool = if picture_s > 0 && picture_s < 4_000_000_000 {
        let syd_sec = (picture_s + 39_600) % 86_400;
        syd_sec >= 82_800 || syd_sec < 21_600
    } else {
        false
    };
    Some(Answer {
        ok: picture_s > 0,
        picture_s,
        curfew,
        planes,
        alts,
        rates,
        squawk_of,
        in_range,
        squawks,
        conflicts,
    })
}
