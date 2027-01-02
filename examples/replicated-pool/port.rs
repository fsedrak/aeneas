//! The std boundary translates each OS result into a single protocol event.
use crate::adapters::{self, Count, Input, Sink, Socket, Source};
use crate::framing;
use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpStream};

pub struct Port<'a, T> {
    device: &'a mut T,
    error: Option<io::Error>,
}
impl<'a, T> Port<'a, T> {
    pub fn new(device: &'a mut T) -> Self {
        Self {
            device,
            error: None,
        }
    }
    pub(crate) fn failure(self) -> io::Error {
        self.error
            .unwrap_or_else(|| io::Error::from(io::ErrorKind::InvalidData))
    }
}
impl<T: Write> Sink for Port<'_, T> {
    fn put(&mut self, bytes: &[u8]) -> Count {
        match self.device.write(bytes) {
            Ok(n) => Count::Wrote(n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => Count::Interrupted,
            Err(e) => {
                self.error = Some(e);
                Count::Failed
            }
        }
    }
}
impl Socket for Port<'_, TcpStream> {
    fn close_write(&mut self) -> bool {
        match self.device.shutdown(Shutdown::Write) {
            Ok(()) => true,
            Err(e) => {
                self.error = Some(e);
                false
            }
        }
    }
}
impl<T: Read> Source for Port<'_, T> {
    fn get(&mut self) -> Input {
        let mut buf = [0u8; 8192];
        match self.device.read(&mut buf) {
            Ok(0) => Input::Eof,
            Ok(n) if n <= buf.len() => Input::Chunk(buf[..n].to_vec()),
            Ok(_) => Input::Failed,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => Input::Interrupted,
            Err(e) => {
                self.error = Some(e);
                Input::Failed
            }
        }
    }
}
pub fn transmit(s: &mut TcpStream, bytes: &[u8]) -> io::Result<()> {
    let mut port = Port::new(s);
    if adapters::transmit(&mut port, bytes) {
        Ok(())
    } else {
        Err(port.failure())
    }
}
struct Reader<'a, T> {
    port: Port<'a, T>,
    limit: usize,
    bytes: Vec<u8>,
    chunk: Vec<u8>,
    eof: bool,
    frame: Option<Vec<u8>>,
}
fn read_chunk<T: Read>(c: &mut Reader<T>) -> bool {
    match adapters::next(&mut c.port) {
        Input::Chunk(bytes) => {
            c.chunk = bytes;
            true
        }
        Input::Eof => {
            c.eof = true;
            false
        }
        _ => false,
    }
}
fn add_chunk<T>(c: &mut Reader<T>) -> bool {
    framing::feed(&mut c.bytes, &c.chunk, c.limit)
}
fn drain_stream<T: Read>(c: &mut Reader<T>) {
    while read_chunk(c) {
        if !add_chunk(c) {
            break;
        }
    }
}
fn at_eof<T>(c: &mut Reader<T>) -> bool {
    c.eof
}
fn release_frame<T>(c: &mut Reader<T>) {
    c.frame = Some(std::mem::take(&mut c.bytes));
}
fn read_frame<T: Read>(c: &mut Reader<T>) {
    drain_stream(c);
    if at_eof(c) {
        release_frame(c);
    }
}
pub fn receive<T: Read>(s: &mut T, limit: usize) -> io::Result<Vec<u8>> {
    let mut r = Reader {
        port: Port::new(s),
        limit,
        bytes: Vec::new(),
        chunk: Vec::new(),
        eof: false,
        frame: None,
    };
    read_frame(&mut r);
    match r.frame {
        Some(data) => Ok(data),
        None => Err(r.port.failure()),
    }
}
