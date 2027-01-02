//! Protocol decisions shared by candidates, leaders and durable voters.
pub mod storage;
use storage::{read_terms, save, Store};

pub fn advance(prepare: bool, ballot: u64, promised: u64, accepted: u64) -> (u64, u64, bool) {
    if prepare {
        if ballot > promised {
            return (ballot, accepted, true);
        }
    } else if (ballot == promised) & (ballot > accepted) {
        return (promised, ballot, true);
    }
    (promised, accepted, false)
}

pub fn quorum(a: bool, b: bool, c: bool) -> bool {
    (a & b) | (b & c) | (a & c)
}

pub fn prefer(new: u64, old: u64) -> bool {
    new > old
}

pub fn vote(store: &mut Store, prepare: bool, ballot: u64, log: &[u8]) -> bool {
    let (promised, accepted) = read_terms(store);
    let (next, last, ack) = advance(prepare, ballot, promised, accepted);
    save(store, next, last, log);
    ack
}

#[cfg(test)]
mod runtime;

#[cfg(not(test))]
#[allow(dead_code)]
#[path = "../durable-pool/durable.rs"]
mod durable;
#[cfg(not(test))]
mod node;
#[cfg(not(test))]
pub fn main() -> std::io::Result<()> {
    node::start()
}

pub mod framing;
pub mod wire;

pub mod adapters;
pub mod bridge;
pub mod cli;
pub mod native;
pub mod peer;
pub mod port;
pub mod retry;
pub mod server;
pub mod tcp;
