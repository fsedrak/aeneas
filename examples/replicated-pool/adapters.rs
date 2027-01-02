//! Shared socket and snapshot I/O. Only one primitive call per trait operation.
pub enum Count {
    Wrote(usize),
    Interrupted,
    Failed,
}
pub trait Sink {
    fn put(&mut self, bytes: &[u8]) -> Count;
}

pub trait Socket: Sink {
    fn close_write(&mut self) -> bool;
}

pub fn write_all<S: Sink>(sink: &mut S, mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        match sink.put(bytes) {
            Count::Wrote(n) => {
                if n == 0 || n > bytes.len() {
                    return false;
                }
                bytes = bytes.split_at(n).1;
            }
            Count::Interrupted => continue,
            Count::Failed => return false,
        }
    }
    true
}

pub fn transmit<S: Socket>(sink: &mut S, bytes: &[u8]) -> bool {
    if !write_all(sink, bytes) {
        return false;
    }
    sink.close_write()
}

pub enum Input {
    Chunk(Vec<u8>),
    Interrupted,
    Eof,
    Failed,
}
pub trait Source {
    fn get(&mut self) -> Input;
}
pub fn next<S: Source>(source: &mut S) -> Input {
    loop {
        match source.get() {
            Input::Interrupted => continue,
            other => return other,
        }
    }
}

/// Unlike a byte stream, a datagram must never be retried from an offset.
pub fn datagram(count: usize, member: bool) -> bool {
    count == 16 && member
}
