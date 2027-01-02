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
