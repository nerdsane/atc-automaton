pub struct Own {
    pub x: i64,
    pub y: i64,
    pub vx: i64,
    pub vy: i64,
    pub a60: i64,
    pub rate: i64,
    pub tgt60: i64,
    pub aim: bool,
}

pub open spec fn pos(p: int, v: int, t: int) -> int {
    p + v * t
}

pub open spec fn alt60_at(a60: int, rate: int, tgt60: int, aim: bool, t: int) -> int {
    if aim && rate > 0 && a60 + rate * t > tgt60 {
        tgt60
    } else if aim && rate < 0 && a60 + rate * t < tgt60 {
        tgt60
    } else {
        a60 + rate * t
    }
}

pub open spec fn apart(dx: int, dy: int, dz: int) -> bool {
    dx * dx + dy * dy >= 324_000_000_000_000 || dz >= 60000 || dz <= -60000
}

pub open spec fn own_of(a: Answer) -> Own {
    Own { x: a.x, y: a.y, vx: a.vx, vy: a.vy, a60: a.alt60, rate: a.rate, tgt60: a.target60, aim: a.has_target }
}

pub open spec fn own_ok(s: Own) -> bool {
    -400_000_000 <= s.x <= 400_000_000 && -400_000_000 <= s.y <= 400_000_000
        && -1_500_000 <= s.vx <= 1_500_000 && -1_500_000 <= s.vy <= 1_500_000
        && -6_000_000 <= s.a60 <= 6_000_000 && -30_000 <= s.rate <= 30_000
        && -6_000_000 <= s.tgt60 <= 6_000_000
}

pub open spec fn other_ok(p: Input_others_value) -> bool {
    -400_000_000 <= p.x <= 400_000_000 && -400_000_000 <= p.y <= 400_000_000
        && -1_500_000 <= p.vx <= 1_500_000 && -1_500_000 <= p.vy <= 1_500_000
        && -2000 <= p.alt <= 99_000 && -30_000 <= p.rate <= 30_000
}

pub open spec fn cleared_ok(c: Input_active_value, ps: i64) -> bool {
    -400_000_000 <= c.x <= 400_000_000 && -400_000_000 <= c.y <= 400_000_000
        && -1_500_000 <= c.vx <= 1_500_000 && -1_500_000 <= c.vy <= 1_500_000
        && -6_000_000 <= c.alt60 <= 6_000_000 && -30_000 <= c.rate <= 30_000
        && -6_000_000 <= c.target60 <= 6_000_000
        && 0 <= (ps as int) - (c.t0 as int) <= 600
}

pub open spec fn floor_ok(s: Own, age: i64, k: int) -> bool {
    alt60_at(s.a60 as int, s.rate as int, s.tgt60 as int, s.aim, (age as int) + 15 * k) >= 180000
}

pub open spec fn safe_plane(s: Own, p: Input_others_value, age: i64, k: int) -> bool {
    apart(
        pos(s.x as int, s.vx as int, (age as int) + 15 * k) - pos(p.x as int, p.vx as int, (age as int) + 15 * k),
        pos(s.y as int, s.vy as int, (age as int) + 15 * k) - pos(p.y as int, p.vy as int, (age as int) + 15 * k),
        alt60_at(s.a60 as int, s.rate as int, s.tgt60 as int, s.aim, (age as int) + 15 * k)
            - alt60_at(60 * (p.alt as int), p.rate as int, 0, false, (age as int) + 15 * k),
    )
}

pub open spec fn safe_cleared(s: Own, c: Input_active_value, ps: i64, age: i64, k: int) -> bool {
    apart(
        pos(s.x as int, s.vx as int, (age as int) + 15 * k)
            - pos(c.x as int, c.vx as int, (ps as int) - (c.t0 as int) + (age as int) + 15 * k),
        pos(s.y as int, s.vy as int, (age as int) + 15 * k)
            - pos(c.y as int, c.vy as int, (ps as int) - (c.t0 as int) + (age as int) + 15 * k),
        alt60_at(s.a60 as int, s.rate as int, s.tgt60 as int, s.aim, (age as int) + 15 * k)
            - alt60_at(c.alt60 as int, c.rate as int, c.target60 as int, c.has_target, (ps as int) - (c.t0 as int) + (age as int) + 15 * k),
    )
}

proof fn lemma_vt(v: int, t: int)
    requires
        -1_500_000 <= v <= 1_500_000,
        0 <= t <= 1000,
    ensures
        -1_500_000_000 <= v * t <= 1_500_000_000,
{
    assert(-1_500_000_000 <= v * t <= 1_500_000_000) by (nonlinear_arith)
        requires -1_500_000 <= v <= 1_500_000, 0 <= t <= 1000;
}

proof fn lemma_rt(r: int, t: int)
    requires
        -30_000 <= r <= 30_000,
        0 <= t <= 1000,
    ensures
        -30_000_000 <= r * t <= 30_000_000,
{
    assert(-30_000_000 <= r * t <= 30_000_000) by (nonlinear_arith)
        requires -30_000 <= r <= 30_000, 0 <= t <= 1000;
}

proof fn lemma_sq(d: int)
    requires
        -4_000_000_000 <= d <= 4_000_000_000,
    ensures
        0 <= d * d <= 16_000_000_000_000_000_000,
{
    assert(0 <= d * d <= 16_000_000_000_000_000_000) by (nonlinear_arith)
        requires -4_000_000_000 <= d <= 4_000_000_000;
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

fn pos_x(p: i128, v: i128, t: i128) -> (r: i128)
    requires
        -400_000_000 <= p <= 400_000_000,
        -1_500_000 <= v <= 1_500_000,
        0 <= t <= 1000,
    ensures
        r == pos(p as int, v as int, t as int),
        -1_900_000_000 <= r <= 1_900_000_000,
{
    proof {
        lemma_vt(v as int, t as int);
    }
    p + v * t
}

fn alt_x(a60: i128, rate: i128, tgt60: i128, aim: bool, t: i128) -> (r: i128)
    requires
        -6_000_000 <= a60 <= 6_000_000,
        -30_000 <= rate <= 30_000,
        -6_000_000 <= tgt60 <= 6_000_000,
        0 <= t <= 1000,
    ensures
        r == alt60_at(a60 as int, rate as int, tgt60 as int, aim, t as int),
        -36_000_000 <= r <= 36_000_000,
{
    proof {
        lemma_rt(rate as int, t as int);
    }
    let raw = a60 + rate * t;
    if aim && rate > 0 && raw > tgt60 {
        tgt60
    } else if aim && rate < 0 && raw < tgt60 {
        tgt60
    } else {
        raw
    }
}

fn apart_x(dx: i128, dy: i128, dz: i128) -> (r: bool)
    requires
        -4_000_000_000 <= dx <= 4_000_000_000,
        -4_000_000_000 <= dy <= 4_000_000_000,
        -100_000_000 <= dz <= 100_000_000,
    ensures
        r == apart(dx as int, dy as int, dz as int),
{
    proof {
        lemma_sq(dx as int);
        lemma_sq(dy as int);
    }
    dx * dx + dy * dy >= 324_000_000_000_000 || dz >= 60000 || dz <= -60000
}

fn floor_x(s: &Own, age: i64, k: i64) -> (r: i128)
    requires
        own_ok(*s),
        0 <= age <= 90,
        0 <= k < 21,
    ensures
        r == alt60_at(s.a60 as int, s.rate as int, s.tgt60 as int, s.aim, (age as int) + 15 * (k as int)),
        -36_000_000 <= r <= 36_000_000,
{
    let t: i128 = (age as i128) + 15 * (k as i128);
    alt_x(s.a60 as i128, s.rate as i128, s.tgt60 as i128, s.aim, t)
}

fn plane_x(s: &Own, p: &Input_others_value, age: i64, k: i64) -> (r: bool)
    requires
        own_ok(*s),
        other_ok(*p),
        0 <= age <= 90,
        0 <= k < 21,
    ensures
        r == safe_plane(*s, *p, age, k as int),
{
    let t: i128 = (age as i128) + 15 * (k as i128);
    let dx = pos_x(s.x as i128, s.vx as i128, t) - pos_x(p.x as i128, p.vx as i128, t);
    let dy = pos_x(s.y as i128, s.vy as i128, t) - pos_x(p.y as i128, p.vy as i128, t);
    let dz = alt_x(s.a60 as i128, s.rate as i128, s.tgt60 as i128, s.aim, t)
        - alt_x(60 * (p.alt as i128), p.rate as i128, 0, false, t);
    apart_x(dx, dy, dz)
}

fn cleared_x(s: &Own, c: &Input_active_value, ps: i64, age: i64, k: i64) -> (r: bool)
    requires
        own_ok(*s),
        cleared_ok(*c, ps),
        0 <= age <= 90,
        0 <= k < 21,
    ensures
        r == safe_cleared(*s, *c, ps, age, k as int),
{
    let t: i128 = (age as i128) + 15 * (k as i128);
    let tc: i128 = (ps as i128) - (c.t0 as i128) + t;
    let dx = pos_x(s.x as i128, s.vx as i128, t) - pos_x(c.x as i128, c.vx as i128, tc);
    let dy = pos_x(s.y as i128, s.vy as i128, t) - pos_x(c.y as i128, c.vy as i128, tc);
    let dz = alt_x(s.a60 as i128, s.rate as i128, s.tgt60 as i128, s.aim, t)
        - alt_x(c.alt60 as i128, c.rate as i128, c.target60 as i128, c.has_target, tc);
    apart_x(dx, dy, dz)
}

fn others_in_range(others: &Vec<(String, Input_others_value)>) -> (r: bool)
    ensures
        r ==> forall|j: int| 0 <= j < others.len() ==> other_ok(others@[j].1),
{
    let n = others.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == others.len(),
            j <= n,
            forall|j2: int| 0 <= j2 < j ==> other_ok(others@[j2].1),
        decreases n - j,
    {
        let p = &others[j].1;
        if p.x < -400_000_000 || p.x > 400_000_000 || p.y < -400_000_000 || p.y > 400_000_000
            || p.vx < -1_500_000 || p.vx > 1_500_000 || p.vy < -1_500_000 || p.vy > 1_500_000
            || p.alt < -2000 || p.alt > 99_000 || p.rate < -30_000 || p.rate > 30_000
        {
            return false;
        }
        j = j + 1;
    }
    true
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

fn active_in_range(active: &Vec<(String, Input_active_value)>, ps: i64) -> (r: bool)
    requires
        0 <= ps <= 1_000_000_000_000,
    ensures
        r ==> forall|j: int| 0 <= j < active.len() ==> cleared_ok(active@[j].1, ps),
{
    let n = active.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == active.len(),
            j <= n,
            0 <= ps <= 1_000_000_000_000,
            forall|j2: int| 0 <= j2 < j ==> cleared_ok(active@[j2].1, ps),
        decreases n - j,
    {
        let c = &active[j].1;
        if c.x < -400_000_000 || c.x > 400_000_000 || c.y < -400_000_000 || c.y > 400_000_000
            || c.vx < -1_500_000 || c.vx > 1_500_000 || c.vy < -1_500_000 || c.vy > 1_500_000
            || c.alt60 < -6_000_000 || c.alt60 > 6_000_000 || c.rate < -30_000 || c.rate > 30_000
            || c.target60 < -6_000_000 || c.target60 > 6_000_000
            || c.t0 < 0 || c.t0 > ps || ps - c.t0 > 600
        {
            return false;
        }
        j = j + 1;
    }
    true
}

fn step_planes(s: &Own, others: &Vec<(String, Input_others_value)>, age: i64, k: i64) -> (r: (bool, usize))
    requires
        own_ok(*s),
        forall|j: int| 0 <= j < others.len() ==> other_ok(others@[j].1),
        0 <= age <= 90,
        0 <= k < 21,
    ensures
        r.0 ==> forall|j: int| 0 <= j < others.len() ==> safe_plane(*s, others@[j].1, age, k as int),
        !r.0 ==> r.1 < others.len(),
{
    let n = others.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == others.len(),
            j <= n,
            own_ok(*s),
            forall|j3: int| 0 <= j3 < others.len() ==> other_ok(others@[j3].1),
            0 <= age <= 90,
            0 <= k < 21,
            forall|j2: int| 0 <= j2 < j ==> safe_plane(*s, others@[j2].1, age, k as int),
        decreases n - j,
    {
        if !plane_x(s, &others[j].1, age, k) {
            return (false, j);
        }
        j = j + 1;
    }
    (true, 0)
}

fn step_cleared(s: &Own, active: &Vec<(String, Input_active_value)>, ps: i64, age: i64, k: i64) -> (r: (bool, usize))
    requires
        own_ok(*s),
        forall|j: int| 0 <= j < active.len() ==> cleared_ok(active@[j].1, ps),
        0 <= age <= 90,
        0 <= k < 21,
    ensures
        r.0 ==> forall|j: int| 0 <= j < active.len() ==> safe_cleared(*s, active@[j].1, ps, age, k as int),
        !r.0 ==> r.1 < active.len(),
{
    let n = active.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == active.len(),
            j <= n,
            own_ok(*s),
            forall|j3: int| 0 <= j3 < active.len() ==> cleared_ok(active@[j3].1, ps),
            0 <= age <= 90,
            0 <= k < 21,
            forall|j2: int| 0 <= j2 < j ==> safe_cleared(*s, active@[j2].1, ps, age, k as int),
        decreases n - j,
    {
        if !cleared_x(s, &active[j].1, ps, age, k) {
            return (false, j);
        }
        j = j + 1;
    }
    (true, 0)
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

fn text(words: &str) -> String {
    let mut out = String::new();
    out.push_str(words);
    out
}

fn role_known(role: &String) -> bool {
    same_bytes(role.as_bytes(), "APP".as_bytes()) || same_bytes(role.as_bytes(), "TWR".as_bytes())
        || same_bytes(role.as_bytes(), "DEP".as_bytes()) || same_bytes(role.as_bytes(), "FLOW".as_bytes())
}

fn refusal(callsign: String, role: String, source: String, why: &str, alt: i64, hdg: i64, spd: i64, priority: i64, clr_version: i64) -> (a: Answer)
    ensures
        !a.approved,
{
    Answer {
        ok: true,
        approved: false,
        callsign,
        role,
        source,
        why: text(why),
        conflict_with: String::new(),
        alt,
        hdg,
        spd,
        priority,
        violations: 0,
        steps: 0,
        min_alt_ft: 0,
        age_s: 0,
        x: 0,
        y: 0,
        alt60: 0,
        vx: 0,
        vy: 0,
        rate: 0,
        target60: 0,
        has_target: false,
        t0: 0,
        clr_version,
    }
}

pub fn call(input: Input) -> (answer: Option<Answer>)
    ensures
        answer matches Some(a) ==> (a.approved ==> (
            a.ok && a.violations == 0 && a.steps == 21 && a.min_alt_ft >= 3000 && 0 <= a.age_s <= 90
                && input.found
                && a.x == input.own.x && a.y == input.own.y && a.alt60 == 60 * input.own.alt
                && (input.hdg == -1 && input.spd == -1 ==> a.vx == input.own.vx && a.vy == input.own.vy)
                && (input.alt == -1 ==> a.rate == input.own.rate && !a.has_target)
                && (input.alt != -1 ==> 3000 <= input.alt && a.has_target && a.target60 == 60 * input.alt)
                && (input.emergency ==> a.priority >= 100)
                && a.t0 == input.picture_s
                && (forall|k: int| 0 <= k < 21 ==> floor_ok(own_of(a), a.age_s, k))
                && (forall|k: int, j: int| 0 <= k < 21 && 0 <= j < input.others.len()
                    ==> safe_plane(own_of(a), input.others@[j].1, a.age_s, k))
                && (forall|k: int, j: int| 0 <= k < 21 && 0 <= j < input.active.len()
                    ==> safe_cleared(own_of(a), input.active@[j].1, input.picture_s, a.age_s, k))
        )),
{
    let Input {
        age_ms,
        picture_s,
        callsign,
        role,
        source,
        alt,
        hdg,
        spd,
        found,
        own,
        others,
        active,
        emergency,
        emergency_cs,
        clr_version,
    } = input;
    let priority: i64 = if emergency && same_bytes(emergency_cs.as_bytes(), callsign.as_bytes()) { 100 } else { 0 };
    if !role_known(&role) {
        return Some(refusal(callsign, role, source, "Only the APP, TWR, DEP or FLOW controller asks for a clearance.", alt, hdg, spd, priority, clr_version));
    }
    if age_ms > 90_000 {
        return Some(refusal(callsign, role, source, "The traffic picture is older than 90 s; wait for the next sweep.", alt, hdg, spd, priority, clr_version));
    }
    let age: i64 = (age_ms / 1000) as i64;
    if age < 0 || age > 90 {
        return Some(refusal(callsign, role, source, "The traffic picture is older than 90 s; wait for the next sweep.", alt, hdg, spd, priority, clr_version));
    }
    if !found {
        return Some(refusal(callsign, role, source, "That callsign is not in the live ADS-B picture.", alt, hdg, spd, priority, clr_version));
    }
    if emergency && priority < 100 {
        return Some(refusal(callsign, role, source, "A sector emergency is active; routine clearances wait until it is resolved.", alt, hdg, spd, priority, clr_version));
    }
    if alt != -1 && alt < 3000 {
        return Some(refusal(callsign, role, source, "The target is below Sydney's locked 3,000 ft minimum safe altitude.", alt, hdg, spd, priority, clr_version));
    }
    if alt > 45000 || alt < -1 {
        return Some(refusal(callsign, role, source, "The target altitude is outside 3,000 to 45,000 ft.", alt, hdg, spd, priority, clr_version));
    }
    if hdg < -1 || hdg > 359 || (spd != -1 && (spd < 100 || spd > 600)) {
        return Some(refusal(callsign, role, source, "A heading is 0 to 359 degrees and a speed 100 to 600 kt.", alt, hdg, spd, priority, clr_version));
    }
    if picture_s < 0 || picture_s > 1_000_000_000_000 {
        return Some(refusal(callsign, role, source, "The picture time is out of range.", alt, hdg, spd, priority, clr_version));
    }
    if own.x < -400_000_000 || own.x > 400_000_000 || own.y < -400_000_000 || own.y > 400_000_000
        || own.vx < -1_500_000 || own.vx > 1_500_000 || own.vy < -1_500_000 || own.vy > 1_500_000
        || own.alt < -2000 || own.alt > 99_000 || own.rate < -30_000 || own.rate > 30_000
        || own.gs < 0 || own.gs > 1_500_000 || own.trk < 0 || own.trk > 359
    {
        return Some(refusal(callsign, role, source, "The aircraft's ADS-B state is out of range.", alt, hdg, spd, priority, clr_version));
    }
    let a60: i64 = 60 * own.alt;
    let mut vx: i64 = own.vx;
    let mut vy: i64 = own.vy;
    if hdg != -1 || spd != -1 {
        let h: i64 = if hdg == -1 { own.trk } else { hdg };
        let sp: i64 = if spd == -1 { own.gs } else { spd * 1000 };
        let sn = sin_e4(h);
        let cs = cos_e4(h);
        proof {
            lemma_sv(sp as int, sn as int);
            lemma_sv(sp as int, cs as int);
        }
        vx = (sp * sn) / 10000;
        vy = (sp * cs) / 10000;
        if vx < -1_500_000 || vx > 1_500_000 || vy < -1_500_000 || vy > 1_500_000 {
            return Some(refusal(callsign, role, source, "The cleared velocity is out of range.", alt, hdg, spd, priority, clr_version));
        }
    }
    let aim: bool = alt != -1;
    let tgt60: i64 = if aim { 60 * alt } else { 0 };
    let rate: i64 = if !aim { own.rate } else if tgt60 > a60 { 1500 } else if tgt60 < a60 { -1500 } else { 0 };
    let s = Own { x: own.x, y: own.y, vx, vy, a60, rate, tgt60, aim };
    if !others_in_range(&others) {
        return Some(refusal(callsign, role, source, "Traffic in the picture is out of range.", alt, hdg, spd, priority, clr_version));
    }
    if !active_in_range(&active, picture_s) {
        return Some(refusal(callsign, role, source, "An active clearance is out of range or stale.", alt, hdg, spd, priority, clr_version));
    }
    let mut clear = true;
    let mut low = false;
    let mut violations: i64 = 0;
    let mut min60: i128 = 36_000_000;
    let mut conflict = String::new();
    let mut k: i64 = 0;
    while k < 21
        invariant
            0 <= k <= 21,
            own_ok(s),
            0 <= age <= 90,
            0 <= picture_s <= 1_000_000_000_000,
            forall|j: int| 0 <= j < others.len() ==> other_ok(others@[j].1),
            forall|j: int| 0 <= j < active.len() ==> cleared_ok(active@[j].1, picture_s),
            0 <= violations <= 3 * k,
            clear ==> violations == 0,
            clear ==> forall|k2: int| 0 <= k2 < k ==> floor_ok(s, age, k2),
            clear ==> forall|k2: int, j: int| 0 <= k2 < k && 0 <= j < others.len() ==> safe_plane(s, others@[j].1, age, k2),
            clear ==> forall|k2: int, j: int| 0 <= k2 < k && 0 <= j < active.len() ==> safe_cleared(s, active@[j].1, picture_s, age, k2),
            -36_000_000 <= min60 <= 36_000_000,
        decreases 21 - k,
    {
        let a_k = floor_x(&s, age, k);
        if a_k < min60 {
            min60 = a_k;
        }
        if a_k < 180000 {
            clear = false;
            low = true;
            violations = violations + 1;
        }
        let (p_ok, pj) = step_planes(&s, &others, age, k);
        if !p_ok {
            if conflict.len() == 0 {
                conflict = others[pj].0.clone();
            }
            clear = false;
            violations = violations + 1;
        }
        let (c_ok, cj) = step_cleared(&s, &active, picture_s, age, k);
        if !c_ok {
            if conflict.len() == 0 {
                conflict = active[cj].0.clone();
            }
            clear = false;
            violations = violations + 1;
        }
        k = k + 1;
    }
    let min_alt_ft: i64 = (min60 / 60) as i64;
    let approved = clear && violations == 0 && min_alt_ft >= 3000;
    let why = if approved {
        text("System 0 approved: 5 nm or 1,000 ft from all live traffic and active clearances, and at or above 3,000 ft, at all 21 steps.")
    } else if low {
        text("The cleared path goes below Sydney's 3,000 ft floor within 300 s.")
    } else {
        text("The cleared path loses both 5 nm and 1,000 ft from other traffic within 300 s.")
    };
    let a = Answer {
        ok: true,
        approved,
        callsign,
        role,
        source,
        why,
        conflict_with: conflict,
        alt,
        hdg,
        spd,
        priority,
        violations,
        steps: 21,
        min_alt_ft,
        age_s: age,
        x: s.x,
        y: s.y,
        alt60: s.a60,
        vx: s.vx,
        vy: s.vy,
        rate: s.rate,
        target60: s.tgt60,
        has_target: s.aim,
        t0: picture_s,
        clr_version,
    };
    assert(own_of(a) == s);
    Some(a)
}
