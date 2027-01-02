//! Inbound voter. The lock covers the term read through the response snapshot.
//! No socket I/O takes place while the voter is locked.
use crate::{
    adapters::{self, Input, Socket, Source},
    advance, framing,
    server::Connection,
    wire,
};

pub trait Device: Source + Socket {
    fn read_timeout(&mut self, ms: u64) -> bool;
    fn write_timeout(&mut self, ms: u64) -> bool;
    fn nodelay(&mut self, enabled: bool) -> bool;
    fn client(&mut self, op: u8, id: u32, v: u32) -> bool;
    fn lock_terms(&mut self) -> (u64, u64);
    fn persist(&mut self, high: u64, last: u64, log: &[u8]);
    fn contact(&mut self);
    fn snapshot(&mut self) -> Vec<u8>;
    fn unlock(&mut self);
}

pub struct Session<D>(pub D);
impl<D: Device> Source for Session<D> {
    fn get(&mut self) -> Input {
        self.0.get()
    }
}

fn tags(mut log: &[u8]) -> bool {
    while !log.is_empty() {
        if log.len() < 29 || log[4] > 2 {
            return false;
        }
        log = log.split_at(29).1;
    }
    true
}

fn decode(head: &[u8], len: &[u8], log: &[u8]) -> Option<(u8, u64)> {
    if head.len() != 9 || len.len() != 4 {
        return None;
    }
    let (op, b) = wire::unrequest([
        head[0], head[1], head[2], head[3], head[4], head[5], head[6], head[7], head[8],
    ]);
    let n = wire::unlength([len[0], len[1], len[2], len[3]]).0;
    if !framing::payload(log, n) || !wire::size_ok(n) || !tags(log) {
        return None;
    }
    Some((op, b))
}

struct Inbound<'a, D> {
    device: &'a mut D,
    request: &'a [u8],
    log: &'a [u8],
    op: u8,
    b: u64,
    response: Option<(bool, u64, u64, Vec<u8>)>,
    sent: bool,
}
fn admitted<D>(c: &mut Inbound<D>) -> bool {
    wire::route(c.op, c.b, true, c.log.is_empty())
}
fn respond<D: Device>(d: &mut D, op: u8, b: u64, log: &[u8]) -> (bool, u64, u64, Vec<u8>) {
    let (h, l) = d.lock_terms();
    let (change, prepare, pong) = wire::action(op, b, h, l);
    let (high, last, yes) = if change {
        let (next, accepted, ack) = advance(prepare, b, h, l);
        d.persist(next, accepted, log);
        (next, accepted, ack)
    } else {
        (h, l, pong)
    };
    if yes {
        d.contact();
    }
    let body = if yes && prepare {
        d.snapshot()
    } else {
        Vec::new()
    };
    d.unlock();
    (yes, high, last, body)
}
fn process_vote<D: Device>(c: &mut Inbound<D>) {
    c.response = Some(respond(c.device, c.op, c.b, c.log));
}
fn send_reply<D: Device>(c: &mut Inbound<D>) {
    let Some((yes, h, l, log)) = c.response.take() else {
        return;
    };
    let header = wire::response(if yes { 1 } else { 0 }, h, l, log.len() as u32);
    let bytes = framing::encode_reply(c.request, &header, &log);
    c.sent = adapters::transmit(c.device, &bytes);
}
fn handle_rpc<D: Device>(c: &mut Inbound<D>) {
    if admitted(c) {
        process_vote(c);
        send_reply(c);
    }
}

impl<D: Device> Connection for Session<D> {
    fn read_timeout(&mut self, ms: u64) -> bool {
        self.0.read_timeout(ms)
    }
    fn write_timeout(&mut self, ms: u64) -> bool {
        self.0.write_timeout(ms)
    }
    fn nodelay(&mut self, enabled: bool) -> bool {
        self.0.nodelay(enabled)
    }
    fn client(&mut self, op: u8, id: u32, v: u32) -> bool {
        self.0.client(op, id, v)
    }
    fn peer(&mut self, bytes: &[u8], head: &[u8], len: &[u8], log: &[u8]) -> bool {
        let Some((op, b)) = decode(head, len, log) else {
            return false;
        };
        let mut ctx = Inbound {
            device: &mut self.0,
            op,
            b,
            request: bytes,
            log,
            response: None,
            sent: false,
        };
        handle_rpc(&mut ctx);
        ctx.sent
    }
}
