//! OS primitives for tcp::Tcp. A live stream belongs to one exchange.
use crate::adapters::{Count, Input, Sink, Socket, Source};
use crate::port::Port;
use crate::tcp::System;
use std::{
    io,
    net::{SocketAddr, TcpStream},
    thread,
    time::Duration,
};

#[derive(Default)]
pub struct Native {
    stream: Option<TcpStream>,
    pub error: Option<io::Error>,
}

impl Native {
    fn configure(&mut self, f: impl FnOnce(&TcpStream) -> io::Result<()>) -> bool {
        let Some(s) = self.stream.as_ref() else {
            return false;
        };
        self.error = f(s).err();
        self.error.is_none()
    }
}

impl System for Native {
    fn connect(&mut self, addr: SocketAddr, millis: u64) -> bool {
        match TcpStream::connect_timeout(&addr, Duration::from_millis(millis)) {
            Ok(stream) => {
                self.stream = Some(stream);
                self.error = None;
                true
            }
            Err(e) => {
                self.stream = None;
                self.error = Some(e);
                false
            }
        }
    }
    fn read_timeout(&mut self, millis: u64) -> bool {
        self.configure(|s| s.set_read_timeout(Some(Duration::from_millis(millis))))
    }
    fn write_timeout(&mut self, millis: u64) -> bool {
        self.configure(|s| s.set_write_timeout(Some(Duration::from_millis(millis))))
    }
    fn nodelay(&mut self, enabled: bool) -> bool {
        self.configure(|s| s.set_nodelay(enabled))
    }
    fn release(&mut self) {
        self.stream = None
    }
    fn sleep(&mut self, millis: u64) {
        thread::sleep(Duration::from_millis(millis))
    }
}

impl Sink for Native {
    fn put(&mut self, bytes: &[u8]) -> Count {
        let Some(s) = self.stream.as_mut() else {
            return Count::Failed;
        };
        let mut p = Port::new(s);
        let result = p.put(bytes);
        if matches!(result, Count::Failed) {
            self.error = Some(p.failure())
        }
        result
    }
}
impl Socket for Native {
    fn close_write(&mut self) -> bool {
        let Some(s) = self.stream.as_mut() else {
            return false;
        };
        let mut p = Port::new(s);
        let ok = p.close_write();
        if !ok {
            self.error = Some(p.failure())
        }
        ok
    }
}
impl Source for Native {
    fn get(&mut self) -> Input {
        let Some(s) = self.stream.as_mut() else {
            return Input::Failed;
        };
        let mut p = Port::new(s);
        let result = p.get();
        if matches!(result, Input::Failed) {
            self.error = Some(p.failure())
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{net::TcpListener, time::Instant};

    #[test]
    fn native_options_and_timeout() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut n = Native::default();
        assert!(n.connect(listener.local_addr().unwrap(), 2000));
        let (_held, _) = listener.accept().unwrap();
        assert!(n.read_timeout(250) && n.write_timeout(750) && n.nodelay(true));
        let s = n.stream.as_ref().unwrap();
        assert!(s.nodelay().unwrap());
        for (actual, ms) in [(s.read_timeout(), 250), (s.write_timeout(), 750)] {
            assert!(actual.unwrap().unwrap().as_millis().abs_diff(ms) <= 20);
        }
        let start = Instant::now();
        assert!(matches!(n.get(), Input::Failed));
        assert!(matches!(
            n.error.take().unwrap().kind(),
            io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
        ));
        assert!(start.elapsed() >= Duration::from_millis(220));
        n.release();
        assert!(n.stream.is_none());
        assert!(!n.read_timeout(100) && !n.write_timeout(100) && !n.nodelay(true));
        assert!(matches!(n.get(), Input::Failed));
        assert!(matches!(n.put(&[1]), Count::Failed));
        assert!(!n.close_write());
    }
}
