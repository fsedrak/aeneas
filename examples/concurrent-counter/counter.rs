//! The same instruction streams drive the native runner and the Lean scheduler.
pub enum Parent {
    Spawn(bool),
    Join(bool),
}

pub enum Op {
    Acquire,
    Read,
    WriteNext,
    Release,
}

pub fn parent() -> [Parent; 4] {
    [
        Parent::Spawn(false),
        Parent::Spawn(true),
        Parent::Join(false),
        Parent::Join(true),
    ]
}

pub fn worker() -> [Op; 4] {
    [Op::Acquire, Op::Read, Op::WriteNext, Op::Release]
}

pub fn initial() -> u64 {
    0
}

pub fn increment(snapshot: u64) -> u64 {
    snapshot + 1
}
