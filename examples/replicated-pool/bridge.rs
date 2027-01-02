//! Executable adapters shared with the Aeneas extraction.
use crate::{cli, retry, wire};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};

pub fn socket(a: cli::Address) -> SocketAddr {
    if a.v6 {
        SocketAddr::V6(SocketAddrV6::new(
            Ipv6Addr::from(a.bits.to_be_bytes()),
            a.port,
            0,
            a.scope,
        ))
    } else {
        SocketAddr::V4(SocketAddrV4::new(
            Ipv4Addr::from((a.bits as u32).to_be_bytes()),
            a.port,
        ))
    }
}

pub trait Channel {
    fn exchange(&mut self, destination: SocketAddr, packet: [u8; 9]) -> Option<Vec<u8>>;
    fn pause(&mut self);
}
pub struct Client<T> {
    pub io: T,
    pub group: Option<cli::Group>,
}
fn rpc<T: Channel>(io: &mut T, a: cli::Address, op: u8, k: u32, v: u32) -> Option<cli::Response> {
    let Some(bytes) = io.exchange(socket(a), wire::client(op, k, v)) else {
        return None;
    };
    cli::response(&bytes, op, k)
}
impl<T: Channel> retry::Exchange for Client<T> {
    fn attempt(&mut self, peer: u8, key: u32, submit: Option<u32>) -> retry::Reply {
        let Some(g) = self.group else {
            return retry::Reply::Pending;
        };
        let Some(a) = cli::route(g, peer) else {
            return retry::Reply::Pending;
        };
        if peer == 2 {
            self.io.pause()
        }
        let (op, id, v) = cli::fields(key, submit);
        match rpc(&mut self.io, a, op, id, v) {
            Some(cli::Response::Found(i, x, t, d)) => retry::Reply::Found(i, x, t, d),
            Some(cli::Response::Absent) => retry::Reply::Absent,
            _ => retry::Reply::Pending,
        }
    }
}
impl<T: Channel> cli::Driver for Client<T> {
    fn once(&mut self, a: cli::Address, op: u8, k: u32, v: u32) -> Option<cli::Response> {
        rpc(&mut self.io, a, op, k, v)
    }
    fn retry(&mut self, g: cli::Group, k: u32, v: Option<u32>) -> cli::Completed {
        self.group = Some(g);
        match retry::run(self, k, v) {
            retry::Output::Stored(i, x) => cli::Completed::Stored(i, x),
            retry::Output::Absent => cli::Completed::Absent,
            retry::Output::Row(i, x, t, d) => cli::Completed::Row(i, x, t, d),
        }
    }
}
impl cli::Sink for Vec<u8> {
    fn byte(&mut self, b: u8) {
        self.push(b)
    }
}
pub fn run<T: Channel>(io: T, plan: Option<cli::Plan>) -> (u8, Vec<u8>, T) {
    let mut driver = Client { io, group: None };
    let mut bytes = Vec::new();
    let code = cli::invoke(&mut driver, &mut bytes, plan);
    (code, bytes, driver.io)
}
