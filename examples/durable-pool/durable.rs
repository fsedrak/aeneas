//! Durable decisions for a single-writer coordinator.
pub mod transport;
use transport::{load, persist, transmit, Port};

/// Present, payload, lease generation, expiry (Unix milliseconds), completed.
pub type Record = (bool, u32, u32, u64, bool);
/// Operation (submit/lease/reply), value, generation, now, requested expiry.
pub type Event = (u8, u32, u32, u64, u64);

pub fn transition(r: Record, e: Event) -> (Record, bool) {
    let (present, value, generation, expiry, done) = r;
    let (op, data, token, now, until) = e;
    if (op == 0) & !present {
        return ((true, data, 0, 0, false), false);
    }
    let live = present & !done;
    if (op == 1) & live & (now >= expiry) & (until > now) & (token > generation) {
        return ((true, value, token, until, false), true);
    }
    if (op == 2) & live & (token != 0) & (token == generation) & (data == value) & (now < expiry) {
        return ((true, value, generation, expiry, true), false);
    }
    (r, false)
}

/// Match the identity worker of the streaming pool. Preserve both fencing fields.
pub fn respond(request: (u32, u32, u32)) -> (u32, u32, u32) {
    let (id, value, epoch) = request;
    (id, value, epoch)
}

pub fn handle(port: &Port, id: u32, event: Event) {
    let old = load(port, id);
    let (next, send) = transition(old, event);
    persist(port, id, next);
    if send {
        transmit(port, id, next);
    }
}

#[cfg(test)]
#[path = "runtime.rs"]
mod tests;
