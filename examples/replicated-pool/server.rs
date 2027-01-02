//! A listener owns at most one pending socket. Each dispatch transfers it
//! to an independent handler. An accept error starts a fresh iteration.
use crate::{
    adapters::{self, Input, Source},
    framing, wire,
};

pub trait Acceptor<T> {
    fn accept(&mut self) -> Option<T>;
    fn spawn(&mut self, socket: T);
}
pub struct Listener<L, T> {
    pub io: L,
    pub pending: Option<T>,
}
pub fn receive_tcp<T, L: Acceptor<T>>(l: &mut Listener<L, T>) -> bool {
    l.pending = l.io.accept();
    l.pending.is_some()
}
pub fn dispatch<T, L: Acceptor<T>>(l: &mut Listener<L, T>) {
    if let Some(socket) = l.pending.take() {
        l.io.spawn(socket)
    }
}
pub trait Connection: Source {
    fn read_timeout(&mut self, ms: u64) -> bool;
    fn write_timeout(&mut self, ms: u64) -> bool;
    fn nodelay(&mut self, enabled: bool) -> bool;
    fn client(&mut self, op: u8, id: u32, value: u32) -> bool;
    fn peer(&mut self, bytes: &[u8], head: &[u8], len: &[u8], log: &[u8]) -> bool;
}

fn route<C: Connection>(s: &mut C, bytes: &[u8], identity: &[u8]) -> bool {
    if framing::client(bytes) {
        let packet = [
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            bytes[8],
        ];
        let (op, id, v) = wire::unclient(packet);
        if op < 10 || op > 12 {
            return false;
        }
        return s.client(op, id, v);
    }
    let Some((head, len, log)) = framing::request(bytes, identity) else {
        return false;
    };
    s.peer(bytes, head, len, log)
}

fn drain<C: Connection>(s: &mut C, identity: &[u8], limit: usize) -> bool {
    let mut bytes = Vec::new();
    loop {
        match adapters::next(s) {
            Input::Eof => return route(s, &bytes, identity),
            Input::Chunk(chunk) => {
                if !framing::feed(&mut bytes, &chunk, limit) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

pub fn serve<C: Connection>(s: &mut C, identity: &[u8]) -> bool {
    if !s.read_timeout(200) {
        return false;
    }
    if !s.write_timeout(200) {
        return false;
    }
    if !s.nodelay(true) {
        return false;
    }
    drain(s, identity, 1900557 + identity.len())
}
