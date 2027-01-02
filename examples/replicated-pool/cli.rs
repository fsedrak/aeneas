//! Pure byte-level client grammar shared by the CLI and the Lean extraction.
fn pop(s: &[u8]) -> Option<(u8, &[u8])> {
    if s.is_empty() {
        return None;
    }
    Some((s[0], s.split_at(1).1))
}

fn strip<'a>(mut s: &'a [u8], mut prefix: &[u8]) -> Option<&'a [u8]> {
    while let Some((b, p)) = pop(prefix) {
        let Some((a, t)) = pop(s) else {
            return None;
        };
        if a != b {
            return None;
        }
        s = t;
        prefix = p;
    }
    Some(s)
}
fn exact(s: &[u8], word: &[u8]) -> bool {
    match strip(s, word) {
        Some(t) => t.is_empty(),
        None => false,
    }
}
fn digit(n: u64, b: u8) -> Option<u64> {
    if b < 48 || b > 57 {
        return None;
    }
    let v = (n as u128) * 10 + (b as u128 - 48);
    if v > 18446744073709551615 {
        return None;
    }
    Some(v as u64)
}
// A zero terminator means the end of an argv token, never a NUL byte.
fn number(mut s: &[u8], end: u8) -> Option<(u64, &[u8])> {
    let mut n = 0;
    let mut seen = false;
    while let Some((b, t)) = pop(s) {
        if end != 0 && b == end {
            if seen {
                return Some((n, t));
            }
            return None;
        }
        let Some(v) = digit(n, b) else {
            return None;
        };
        n = v;
        seen = true;
        s = t;
    }
    if seen && end == 0 {
        Some((n, s))
    } else {
        None
    }
}
fn small(s: &[u8], end: u8) -> Option<(u32, &[u8])> {
    let Some((n, t)) = number(s, end) else {
        return None;
    };
    if n > 4294967295 {
        return None;
    }
    Some((n as u32, t))
}
pub fn flag(s: &[u8]) -> Option<bool> {
    if exact(s, b"true\n") {
        return Some(true);
    }
    if exact(s, b"false\n") {
        return Some(false);
    }
    None
}

pub enum Request {
    Status,
    Get(bool, u32),
    Submit(bool, u32, u32),
}

fn argument(s: &[u8]) -> Option<u32> {
    match strip(s, b"+") {
        Some(rest) => unsigned(rest),
        None => unsigned(s),
    }
}
fn unsigned(digits: &[u8]) -> Option<u32> {
    match small(digits, 0) {
        Some((n, _)) => Some(n),
        None => None,
    }
}

// argc includes program and endpoint. Missing numeric fields use empty slices.
pub fn request(name: &[u8], argc: usize, id: &[u8], value: &[u8]) -> Option<Request> {
    if argc == 3 {
        if exact(name, b"status") {
            return Some(Request::Status);
        }
        return None;
    }
    let Some(key) = argument(id) else {
        return None;
    };
    if argc == 4 {
        if exact(name, b"get") {
            return Some(Request::Get(false, key));
        }
        if exact(name, b"retry-get") {
            return Some(Request::Get(true, key));
        }
        return None;
    }
    if argc == 5 {
        let Some(v) = argument(value) else {
            return None;
        };
        if exact(name, b"submit") {
            return Some(Request::Submit(false, key, v));
        }
        if exact(name, b"retry-submit") {
            return Some(Request::Submit(true, key, v));
        }
    }
    None
}
pub fn fields(id: u32, submit: Option<u32>) -> (u8, u32, u32) {
    match submit {
        Some(v) => (11, id, v),
        None => (12, id, 0),
    }
}
pub enum Response {
    NoQuorum,
    Absent,
    Found(u32, u32, u32, bool),
    Status(bool, u64, u64, u64),
}
fn status(s: &[u8], leader: bool) -> Option<Response> {
    let Some((high, t)) = number(s, 32) else {
        return None;
    };
    let Some((last, t)) = number(t, 32) else {
        return None;
    };
    let Some((count, t)) = number(t, 10) else {
        return None;
    };
    if !t.is_empty() || last > high || count > 65536 {
        return None;
    }
    Some(Response::Status(leader, high, last, count))
}
fn row(s: &[u8], key: u32) -> Option<Response> {
    let Some((id, t)) = small(s, 32) else {
        return None;
    };
    if id != key {
        return None;
    }
    let Some((v, t)) = small(t, 32) else {
        return None;
    };
    let Some((generation, t)) = small(t, 32) else {
        return None;
    };
    let Some(done) = flag(t) else {
        return None;
    };
    Some(Response::Found(id, v, generation, done))
}
pub fn response(s: &[u8], op: u8, key: u32) -> Option<Response> {
    if s.len() > 256 {
        return None;
    }
    if op == 10 {
        if let Some(t) = strip(s, b"leader ") {
            return status(t, true);
        }
        if let Some(t) = strip(s, b"follower ") {
            return status(t, false);
        }
        return None;
    }
    if (op != 11) & (op != 12) {
        return None;
    }
    if exact(s, b"NO_QUORUM\n") {
        return Some(Response::NoQuorum);
    }
    if exact(s, b"ABSENT\n") {
        if op == 12 {
            return Some(Response::Absent);
        }
        return None;
    }
    let Some(t) = strip(s, b"OK ") else {
        return None;
    };
    row(t, key)
}

// Numeric endpoints. Each parser consumes its requested terminator.
#[derive(Clone, Copy)]
pub struct Address {
    pub v6: bool,
    pub bits: u128,
    pub scope: u32,
    pub port: u16,
}

fn octet(s: &[u8], end: u8) -> Option<(u8, &[u8])> {
    let Some((n, t)) = number(s, end) else {
        return None;
    };
    if n > 255 {
        return None;
    }
    if let Some(u) = strip(s, b"0") {
        if !starts(u, end) {
            return None;
        }
    }
    Some((n as u8, t))
}
fn starts(s: &[u8], b: u8) -> bool {
    match pop(s) {
        Some((x, _)) => x == b,
        None => false,
    }
}
fn ipv4(s: &[u8], end: u8) -> Option<(u32, &[u8])> {
    let Some((a, s)) = octet(s, 46) else {
        return None;
    };
    let Some((b, s)) = octet(s, 46) else {
        return None;
    };
    let Some((c, s)) = octet(s, 46) else {
        return None;
    };
    let Some((d, s)) = octet(s, end) else {
        return None;
    };
    Some((u32::from_be_bytes([a, b, c, d]), s))
}

fn hex(b: u8) -> Option<u16> {
    if (b >= 48) & (b <= 57) {
        return Some((b & 15) as u16);
    }
    let c = b | 32;
    if (c >= 97) & (c <= 102) {
        return Some(((c & 15) as u16) + 9);
    }
    None
}
fn extend(n: u16, s: &[u8]) -> (u16, &[u8]) {
    let Some((b, t)) = pop(s) else { return (n, s) };
    let Some(x) = hex(b) else { return (n, s) };
    ((n << 4) | x, t)
}
fn hextet(s: &[u8]) -> Option<(u16, &[u8])> {
    let Some((b, t)) = pop(s) else { return None };
    let Some(n) = hex(b) else { return None };
    let (n, t) = extend(n, t);
    let (n, t) = extend(n, t);
    Some(extend(n, t))
}

// One step per 16-bit slot. A double colon reserves at least one
// zero slot. Left words shift on every step, right words only on input.
enum Mode {
    First,
    Next,
    Low(u16),
    Finished,
}
struct State<'a> {
    left: u128,
    right: u128,
    gap: bool,
    mode: Mode,
    s: &'a [u8],
}
fn put<'a>(l: u128, r: u128, gap: bool, x: u16, m: Mode, s: &'a [u8]) -> State<'a> {
    if gap {
        State {
            left: l << 16,
            right: (r << 16) | (x as u128),
            gap,
            mode: m,
            s,
        }
    } else {
        State {
            left: (l << 16) | (x as u128),
            right: r,
            gap,
            mode: m,
            s,
        }
    }
}
fn component(l: u128, r: u128, gap: bool, s: &[u8], stop: u8) -> Option<State<'_>> {
    let Some((x, t)) = hextet(s) else { return None };
    if starts(t, 46) {
        let Some((v, u)) = ipv4(s, stop) else {
            return None;
        };
        return Some(put(l, r, gap, (v >> 16) as u16, Mode::Low(v as u16), u));
    }
    Some(put(l, r, gap, x, Mode::Next, t))
}
fn double(s: &[u8]) -> Option<&[u8]> {
    let Some(t) = strip(s, b":") else { return None };
    strip(t, b":")
}
fn slot(st: Option<State<'_>>, stop: u8) -> Option<State<'_>> {
    let Some(State {
        left: l,
        right: r,
        gap,
        mode,
        s,
    }) = st
    else {
        return None;
    };
    match mode {
        Mode::Low(x) => return Some(put(l, r, gap, x, Mode::Finished, s)),
        Mode::Finished => {
            if gap {
                return Some(State {
                    left: l << 16,
                    right: r,
                    gap,
                    mode: Mode::Finished,
                    s,
                });
            }
            return None;
        }
        _ => (),
    }
    if gap && starts(s, stop) {
        return Some(State {
            left: l << 16,
            right: r,
            gap,
            mode: Mode::Next,
            s,
        });
    }
    if !gap {
        if let Some(t) = double(s) {
            return Some(State {
                left: l << 16,
                right: r,
                gap: true,
                mode: Mode::First,
                s: t,
            });
        }
    }
    match mode {
        Mode::First => component(l, r, gap, s, stop),
        Mode::Next => match strip(s, b":") {
            Some(t) => component(l, r, gap, t, stop),
            None => None,
        },
        _ => None,
    }
}
fn ipv6(s: &[u8], stop: u8) -> Option<(u128, &[u8])> {
    let a = Some(State {
        left: 0,
        right: 0,
        gap: false,
        mode: Mode::First,
        s,
    });
    let a = slot(slot(a, stop), stop);
    let a = slot(slot(a, stop), stop);
    let a = slot(slot(a, stop), stop);
    let Some(st) = slot(slot(a, stop), stop) else {
        return None;
    };
    let v = st.left | st.right;
    match st.mode {
        Mode::Low(_) => None,
        Mode::Finished => Some((v, st.s)),
        _ => match pop(st.s) {
            Some((b, t)) if b == stop => Some((v, t)),
            _ => None,
        },
    }
}
fn host(s: &[u8]) -> Option<(bool, u128, u32, &[u8])> {
    let Some(t) = strip(s, b"[") else {
        let Some((v, u)) = ipv4(s, 58) else {
            return None;
        };
        return Some((false, v as u128, 0, u));
    };
    if let Some((v, u)) = ipv6(t, 93) {
        let Some(w) = strip(u, b":") else { return None };
        return Some((true, v, 0, w));
    }
    let Some((v, u)) = ipv6(t, 37) else {
        return None;
    };
    let Some((scope, u)) = small(u, 93) else {
        return None;
    };
    let Some(w) = strip(u, b":") else { return None };
    Some((true, v, scope, w))
}
fn endpoint(s: &[u8], end: u8) -> Option<(Address, &[u8])> {
    let Some((v6, bits, scope, t)) = host(s) else {
        return None;
    };
    let Some((port, u)) = number(t, end) else {
        return None;
    };
    if port > 65535 {
        return None;
    }
    Some((
        Address {
            v6,
            bits,
            scope,
            port: port as u16,
        },
        u,
    ))
}
fn same(a: Address, b: Address) -> bool {
    (a.v6 == b.v6) & (a.bits == b.bits) & (a.scope == b.scope) & (a.port == b.port)
}
fn usable(a: Address) -> bool {
    (a.bits != 0) & (a.port != 0)
}
pub type Group = (Address, Address, Address);
pub fn peers(s: &[u8]) -> Option<Group> {
    let Some((a, t)) = endpoint(s, 44) else {
        return None;
    };
    let Some((b, t)) = endpoint(t, 44) else {
        return None;
    };
    let Some((c, _)) = endpoint(t, 0) else {
        return None;
    };
    if !(usable(a) & usable(b) & usable(c)) {
        return None;
    }
    if same(a, b) | same(a, c) | same(b, c) {
        return None;
    }
    Some((a, b, c))
}
pub fn route(g: Group, i: u8) -> Option<Address> {
    match i {
        0 => Some(g.0),
        1 => Some(g.1),
        2 => Some(g.2),
        _ => None,
    }
}
pub enum Plan {
    Once(Address, u8, u32, u32),
    Retry(Group, u32, Option<u32>),
}
fn data(s: &[u8], again: bool, k: u32, v: Option<u32>) -> Option<Plan> {
    if again {
        let Some(g) = peers(s) else { return None };
        return Some(Plan::Retry(g, k, v));
    }
    let Some((a, _)) = endpoint(s, 0) else {
        return None;
    };
    let (op, id, x) = fields(k, v);
    Some(Plan::Once(a, op, id, x))
}
pub fn dispatch(name: &[u8], argc: usize, s: &[u8], id: &[u8], value: &[u8]) -> Option<Plan> {
    match request(name, argc, id, value) {
        None => None,
        Some(Request::Status) => match endpoint(s, 0) {
            Some((a, _)) => Some(Plan::Once(a, 10, 0, 0)),
            None => None,
        },
        Some(Request::Get(r, k)) => data(s, r, k, None),
        Some(Request::Submit(r, k, v)) => data(s, r, k, Some(v)),
    }
}

pub trait Sink {
    fn byte(&mut self, b: u8);
}
fn text<T: Sink>(out: &mut T, mut s: &[u8]) {
    while let Some((b, t)) = pop(s) {
        out.byte(b);
        s = t;
    }
}
fn decimal<T: Sink>(out: &mut T, n: u64) {
    if n >= 10 {
        decimal(out, n / 10)
    }
    out.byte(48 + (n % 10) as u8);
}
fn field<T: Sink>(out: &mut T, n: u64) {
    out.byte(32);
    decimal(out, n)
}
fn row_line<T: Sink>(out: &mut T, k: u32, v: u32, g: u32, d: bool) {
    text(out, b"OK");
    field(out, k as u64);
    field(out, v as u64);
    field(out, g as u64);
    if d {
        text(out, b" true\n")
    } else {
        text(out, b" false\n")
    }
}
pub fn display<T: Sink>(out: &mut T, r: Response) -> u8 {
    match r {
        Response::NoQuorum => {
            text(out, b"NO_QUORUM\n");
            return 3;
        }
        Response::Absent => text(out, b"ABSENT\n"),
        Response::Found(k, v, g, d) => row_line(out, k, v, g, d),
        Response::Status(leader, h, l, n) => {
            if leader {
                text(out, b"leader")
            } else {
                text(out, b"follower")
            }
            field(out, h);
            field(out, l);
            field(out, n);
            out.byte(10);
        }
    }
    0
}
pub fn stored<T: Sink>(out: &mut T, k: u32, v: u32) {
    text(out, b"STORED");
    field(out, k as u64);
    field(out, v as u64);
    out.byte(10);
}

// The driver provides the effectful RPC and retry operations. This code
// selects the operation, the formatter and the exit status.
pub enum Completed {
    Stored(u32, u32),
    Absent,
    Row(u32, u32, u32, bool),
}
pub trait Driver {
    fn once(&mut self, a: Address, op: u8, k: u32, v: u32) -> Option<Response>;
    fn retry(&mut self, g: Group, k: u32, v: Option<u32>) -> Completed;
}
pub fn invoke<D: Driver, B: Sink>(d: &mut D, out: &mut B, plan: Option<Plan>) -> u8 {
    match plan {
        None => 1,
        Some(Plan::Once(a, op, k, v)) => match d.once(a, op, k, v) {
            None => 1,
            Some(r) => display(out, r),
        },
        Some(Plan::Retry(g, k, v)) => match d.retry(g, k, v) {
            Completed::Stored(i, x) => {
                stored(out, i, x);
                0
            }
            Completed::Absent => display(out, Response::Absent),
            Completed::Row(i, x, t, f) => display(out, Response::Found(i, x, t, f)),
        },
    }
}
