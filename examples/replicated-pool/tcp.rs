//! Client TCP protocol. Only individual system calls cross this boundary.
use crate::{
    adapters::{self, Input, Socket, Source},
    bridge::Channel,
    framing,
};
use std::net::SocketAddr;

pub trait System: Socket + Source {
    fn connect(&mut self, addr: SocketAddr, millis: u64) -> bool;
    fn read_timeout(&mut self, millis: u64) -> bool;
    fn write_timeout(&mut self, millis: u64) -> bool;
    fn nodelay(&mut self, enabled: bool) -> bool;
    fn release(&mut self);
    fn sleep(&mut self, millis: u64);
}

pub struct Tcp<S>(pub S);

fn response<S: Source>(s: &mut S) -> Option<Vec<u8>> {
    let mut buf = Vec::new();
    loop {
        match adapters::next(s) {
            Input::Eof => return Some(buf),
            Input::Chunk(chunk) => {
                if !framing::feed(&mut buf, &chunk, 256) {
                    return None;
                }
            }
            _ => return None,
        }
    }
}

fn connected<S: System>(s: &mut S, packet: [u8; 9]) -> Option<Vec<u8>> {
    if !s.read_timeout(5000) {
        return None;
    }
    if !s.write_timeout(5000) {
        return None;
    }
    if !s.nodelay(true) {
        return None;
    }
    if !adapters::transmit(s, &packet) {
        return None;
    }
    response(s)
}

impl<S: System> Channel for Tcp<S> {
    fn exchange(&mut self, addr: SocketAddr, packet: [u8; 9]) -> Option<Vec<u8>> {
        if !self.0.connect(addr, 2000) {
            return None;
        }
        let result = connected(&mut self.0, packet);
        self.0.release();
        result
    }
    fn pause(&mut self) {
        self.0.sleep(60)
    }
}
