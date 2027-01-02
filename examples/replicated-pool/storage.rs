use crate::{adapters, port, wire};
use std::fs::{self, File, OpenOptions};

use std::path::PathBuf;

pub const ENTRY: usize = 29;
pub const MAX: usize = ENTRY * 65536;

pub struct Store {
    root: PathBuf,
    directory: File,
    _owner: File,
    identity: Vec<u8>,
    promised: u64,
    accepted: u64,
    log: Vec<u8>,
}

impl Store {
    pub fn open(root: PathBuf, identity: Vec<u8>) -> Self {
        let directory = File::open(&root).unwrap();
        let owner = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(false)
            .open(root.join("lock"))
            .unwrap();
        owner
            .try_lock()
            .expect("another replica owns this directory");
        directory.sync_all().unwrap();
        let mut s = Self {
            root,
            directory,
            _owner: owner,
            identity,
            promised: 0,
            accepted: 0,
            log: Vec::new(),
        };
        let path = s.root.join("vote");
        match fs::metadata(&path) {
            Ok(meta) => {
                let prefix = 20 + s.identity.len();
                assert!(meta.len() <= (2 * (prefix + MAX)) as u64);
                let mut file = File::open(path).unwrap();
                let bytes = port::receive(&mut file, meta.len() as usize).unwrap();
                assert_eq!(bytes.len() as u64, meta.len());
                assert!(bytes.len() >= 2 * prefix && bytes.len() % 2 == 0);
                let (data, check) = bytes.split_at(bytes.len() / 2);
                let (magic, high, last) = wire::unsnapshot(data[..20].try_into().unwrap());
                let log = &data[prefix..];
                assert!(valid_log(log));
                assert!(
                    wire::recovery(
                        magic,
                        high,
                        last,
                        log.is_empty(),
                        data[20..prefix] == s.identity,
                        data.iter()
                            .map(|x| wire::mirror(*x))
                            .eq(check.iter().copied())
                    ),
                    "invalid replica state or membership"
                );
                s.promised = high;
                s.accepted = last;
                s.log = log.to_vec();
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => s.sync(),
            Err(e) => panic!("read state: {e}"),
        }
        s
    }
    pub fn log(&self) -> &[u8] {
        &self.log
    }
    fn encode(&self) -> Vec<u8> {
        let mut b = wire::snapshot(0x51503031, self.promised, self.accepted).to_vec();
        b.extend(&self.identity);
        b.extend(&self.log);
        for i in 0..b.len() {
            b.push(wire::mirror(b[i]));
        }
        b
    }
    fn sync(&self) {
        let mut ctx = Flush {
            store: self,
            file: None,
            committed: false,
        };
        flush(&mut ctx);
        assert!(ctx.committed, "snapshot publication failed");
    }
}

pub fn valid_log(bytes: &[u8]) -> bool {
    bytes.len() <= MAX
        && wire::size_ok(bytes.len() as u32)
        && bytes.chunks_exact(ENTRY).all(|entry| entry[4] <= 2)
}

struct Flush<'a> {
    store: &'a Store,
    file: Option<File>,
    committed: bool,
}
fn create_pending(c: &mut Flush) -> bool {
    #[cfg(test)]
    if FAULT.get() == "create_pending" {
        return false;
    }
    c.file = File::create(c.store.root.join("pending")).ok();
    c.file.is_some()
}
fn write_pending(c: &mut Flush) -> bool {
    #[cfg(test)]
    if FAULT.get() == "write_pending" {
        use std::io::Write;
        c.file
            .as_mut()
            .unwrap()
            .write_all(&c.store.encode()[..7])
            .unwrap();
        return false;
    }
    let mut out = port::Port::new(c.file.as_mut().unwrap());
    let ok = adapters::write_all(&mut out, &c.store.encode());
    #[cfg(test)]
    crash("written");
    ok
}
fn sync_pending(c: &mut Flush) -> bool {
    #[cfg(test)]
    if FAULT.get() == "sync_pending" {
        return false;
    }
    let ok = c.file.as_ref().unwrap().sync_all().is_ok();
    #[cfg(test)]
    crash("synced");
    ok
}
fn replace_vote(c: &mut Flush) -> bool {
    #[cfg(test)]
    if FAULT.get() == "replace_vote" {
        return false;
    }
    let ok = fs::rename(c.store.root.join("pending"), c.store.root.join("vote")).is_ok();
    #[cfg(test)]
    crash("renamed");
    ok
}
fn sync_parent(c: &mut Flush) -> bool {
    #[cfg(test)]
    if FAULT.get() == "sync_parent" {
        return false;
    }
    let ok = c.store.directory.sync_all().is_ok();
    #[cfg(test)]
    crash("durable");
    ok
}
fn mark_durable(c: &mut Flush) {
    c.committed = true;
}
fn flush(c: &mut Flush) {
    if create_pending(c) && write_pending(c) && sync_pending(c) && replace_vote(c) && sync_parent(c)
    {
        mark_durable(c);
    }
}
#[cfg(test)]
fn crash(stage: &str) {
    if std::env::var("VOTE_CRASH").as_deref() == Ok(stage) {
        std::process::exit(86);
    }
}
pub fn read_terms(s: &Store) -> (u64, u64) {
    (s.promised, s.accepted)
}

pub(super) fn save(s: &mut Store, high: u64, last: u64, log: &[u8]) {
    let (changed, replace) = wire::changes(s.promised, s.accepted, high, last);
    if !changed {
        return;
    }
    if replace {
        assert!(valid_log(log));
        s.log = log.to_vec();
    }
    s.promised = high;
    s.accepted = last;
    s.sync();
}

#[cfg(test)]
thread_local! {
    pub(crate) static FAULT: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") };
}
