//! Trusted boundaries: exclusive writer, atomic snapshots, best-effort UDP.
use super::Record;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::net::{SocketAddr, UdpSocket};
use std::path::PathBuf;

pub struct Port {
    root: PathBuf,
    directory: File,
    _owner: File,
    pub socket: UdpSocket,
    pub peers: Vec<SocketAddr>,
}

impl Port {
    pub fn open(root: PathBuf, socket: UdpSocket, peers: Vec<SocketAddr>) -> io::Result<Self> {
        let directory = File::open(&root)?;
        let owner = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(root.join("owner"))?;
        owner.try_lock().map_err(io::Error::from)?;
        directory.sync_all()?;
        Ok(Self {
            root,
            directory,
            _owner: owner,
            socket,
            peers,
        })
    }

    pub fn ids(&self) -> Vec<u32> {
        let mut ids = Vec::new();
        for entry in fs::read_dir(&self.root).expect("list durable state") {
            let name = entry.unwrap().file_name().into_string().unwrap();
            if name == "owner" || name == "pending" {
                continue;
            }
            let id: u32 = name
                .strip_suffix(".job")
                .expect("unexpected state file")
                .parse()
                .unwrap();
            assert_eq!(name, format!("{id}.job"));
            ids.push(id);
        }
        ids.sort_unstable();
        ids
    }
}

fn snapshot(id: u32, r: Record) -> Vec<u8> {
    let mut b = b"AJ01".to_vec();
    b.extend(id.to_be_bytes());
    b.extend(r.1.to_be_bytes());
    b.extend(r.2.to_be_bytes());
    b.extend(r.3.to_be_bytes());
    b.push(u8::from(r.4));
    // Redundancy detects a torn or singly corrupted record, not malicious changes.
    for i in 0..25 {
        b.push(!b[i]);
    }
    b
}

pub fn load(p: &Port, id: u32) -> Record {
    let b = match fs::read(p.root.join(format!("{id}.job"))) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return (false, 0, 0, 0, false),
        Err(e) => panic!("read failed: {e}"),
    };
    assert_eq!(b.len(), 50, "bad snapshot length");
    let r = (
        true,
        word(&b, 8),
        word(&b, 12),
        u64::from_be_bytes(b[16..24].try_into().unwrap()),
        b[24] == 1,
    );
    assert_eq!(b, snapshot(id, r), "invalid snapshot");
    assert_eq!(r.2 == 0, r.3 == 0);
    assert!(!r.4 || r.2 != 0);
    r
}

pub fn persist(p: &Port, id: u32, r: Record) {
    if load(p, id) == r {
        return;
    }
    assert!(r.0);
    let tmp = p.root.join("pending");
    let mut f = File::create(&tmp).expect("open temporary snapshot");
    f.write_all(&snapshot(id, r)).expect("write snapshot");
    f.sync_all().expect("sync snapshot");
    #[cfg(test)]
    failpoint("before_rename");
    fs::rename(tmp, p.root.join(format!("{id}.job"))).expect("commit snapshot");
    #[cfg(test)]
    failpoint("after_rename");
    p.directory.sync_all().expect("sync directory");
    #[cfg(test)]
    failpoint("after_commit");
}

#[cfg(test)]
fn failpoint(stage: &str) {
    if std::env::var("AENEAS_CRASH").as_deref() == Ok(stage) {
        std::process::exit(86);
    }
}

fn word(b: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes(b[offset..offset + 4].try_into().unwrap())
}

pub fn packet(reply: bool, id: u32, value: u32, epoch: u32) -> [u8; 16] {
    let mut b = [0; 16];
    b[..4].copy_from_slice(if reply { b"AR01" } else { b"AQ01" });
    b[4..8].copy_from_slice(&id.to_be_bytes());
    b[8..12].copy_from_slice(&value.to_be_bytes());
    b[12..].copy_from_slice(&epoch.to_be_bytes());
    b
}

pub fn decode(b: &[u8], reply: bool) -> Option<(u32, u32, u32)> {
    if b.len() != 16 || &b[..4] != if reply { b"AR01" } else { b"AQ01" } || word(b, 12) == 0 {
        return None;
    }
    Some((word(b, 4), word(b, 8), word(b, 12)))
}

pub fn transmit(p: &Port, id: u32, r: Record) {
    let index = (u64::from(id) + u64::from(r.2) - 1) % p.peers.len() as u64;
    let _ = p
        .socket
        .send_to(&packet(false, id, r.1, r.2), p.peers[index as usize]);
}
