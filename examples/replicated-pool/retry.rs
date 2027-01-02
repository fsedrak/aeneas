//! One outstanding logical call. Every attempt uses the original key and command.
pub enum Reply {
    Pending,
    Absent,
    Found(u32, u32, u32, bool),
}
pub enum Output {
    Stored(u32, u32),
    Absent,
    Row(u32, u32, u32, bool),
}
pub trait Exchange {
    fn attempt(&mut self, peer: u8, key: u32, submit: Option<u32>) -> Reply;
}
pub fn observe(key: u32, submit: Option<u32>, reply: Reply) -> Option<Output> {
    match reply {
        Reply::Found(id, v, generation, done) => {
            if id != key {
                return None;
            }
            if submit.is_some() {
                Some(Output::Stored(id, v))
            } else {
                Some(Output::Row(id, v, generation, done))
            }
        }
        Reply::Absent if submit.is_none() => Some(Output::Absent),
        _ => None,
    }
}
pub fn rotate(peer: u8) -> u8 {
    match peer {
        0 => 1,
        1 => 2,
        _ => 0,
    }
}
pub fn run<T: Exchange>(net: &mut T, key: u32, submit: Option<u32>) -> Output {
    let mut peer = 0;
    loop {
        let reply = net.attempt(peer, key, submit);
        if let Some(result) = observe(key, submit, reply) {
            return result;
        }
        peer = rotate(peer);
    }
}
