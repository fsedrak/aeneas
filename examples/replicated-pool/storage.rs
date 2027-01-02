use std::fs::{self, File, OpenOptions};
use std::io::Write;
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
        match fs::read(s.root.join("vote")) {
            Ok(bytes) => {
                assert!(bytes.len() >= 40 && bytes.len() % 2 == 0);
                let get = |i| u64::from_be_bytes(bytes[i..i + 8].try_into().unwrap());
                s.promised = get(4);
                s.accepted = get(12);
                s.log = bytes[20 + s.identity.len()..bytes.len() / 2].to_vec();
                assert!(s.log.len() <= MAX && s.log.len() % ENTRY == 0);
                assert!(s.accepted <= s.promised && (s.accepted > 0 || s.log.is_empty()));
                assert_eq!(bytes, s.encode(), "invalid replica state or membership");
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
        let mut b = b"QP01".to_vec();
        b.extend(self.promised.to_be_bytes());
        b.extend(self.accepted.to_be_bytes());
        b.extend(&self.identity);
        b.extend(&self.log);
        for i in 0..b.len() {
            b.push(!b[i]);
        }
        b
    }
    fn sync(&self) {
        let tmp = self.root.join("pending");
        let mut f = File::create(&tmp).unwrap();
        f.write_all(&self.encode()).unwrap();
        f.sync_all().unwrap();
        fs::rename(tmp, self.root.join("vote")).unwrap();
        self.directory.sync_all().unwrap();
    }
}
pub fn read_terms(s: &Store) -> (u64, u64) {
    (s.promised, s.accepted)
}

pub(super) fn save(s: &mut Store, high: u64, last: u64, log: &[u8]) {
    if (high, last) == read_terms(s) {
        return;
    }
    if last != s.accepted {
        assert!(log.len() <= MAX && log.len() % ENTRY == 0);
        s.log = log.to_vec();
    }
    s.promised = high;
    s.accepted = last;
    s.sync();
}
