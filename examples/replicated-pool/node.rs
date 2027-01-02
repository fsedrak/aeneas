//! Three durable voters, one candidate loop per process. The TCP peer
//! network and client endpoint must be trusted and isolated.
use durable::transport::{decode, packet};
use durable::Record;
use replica::storage::{read_terms, Store, ENTRY, MAX};
use replica::{prefer, quorum, vote};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{self, Read, Write},
    net::{SocketAddr, TcpListener, TcpStream, UdpSocket},
    path::PathBuf,
    sync::{mpsc, Arc, Mutex},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

const PREPARE: u8 = 1;
const ACCEPT: u8 = 2;
const PING: u8 = 3;
const STATUS: u8 = 10;
const SUBMIT: u8 = 11;
const GET: u8 = 12;
const RPC: Duration = Duration::from_millis(200);
type Peers = [SocketAddr; 3];
type Client = (u8, u32, u32, TcpStream);
type Event = (u32, durable::Event);

fn frame((id, (op, value, token, now, deadline)): Event) -> Vec<u8> {
    let mut b = id.to_be_bytes().to_vec();
    b.push(op);
    b.extend(value.to_be_bytes());
    b.extend(token.to_be_bytes());
    b.extend(now.to_be_bytes());
    b.extend(deadline.to_be_bytes());
    b
}
fn word(b: &[u8]) -> u32 {
    u32::from_be_bytes(b.try_into().unwrap())
}
fn long(b: &[u8]) -> u64 {
    u64::from_be_bytes(b.try_into().unwrap())
}
fn event(b: &[u8]) -> Event {
    (
        word(&b[..4]),
        (
            b[4],
            word(&b[5..9]),
            word(&b[9..13]),
            long(&b[13..21]),
            long(&b[21..29]),
        ),
    )
}
fn apply(rows: &mut BTreeMap<u32, Record>, (id, cmd): Event) -> bool {
    let (next, send) = durable::transition(rows.get(&id).copied().unwrap_or_default(), cmd);
    if next.0 {
        rows.insert(id, next);
    }
    send
}
fn replay(log: &[u8]) -> BTreeMap<u32, Record> {
    let mut rows = BTreeMap::new();
    for entry in log.chunks_exact(ENTRY) {
        apply(&mut rows, event(entry));
    }
    rows
}
struct Local {
    disk: Store,
    contact: Instant,
}
type Shared = Arc<Mutex<Local>>;
struct Response {
    yes: bool,
    high: u64,
    accepted: u64,
    log: Vec<u8>,
}
fn respond(state: &Shared, op: u8, b: u64, log: &[u8]) -> Response {
    let mut local = state.lock().unwrap();
    let yes = match op {
        PREPARE | ACCEPT => vote(&mut local.disk, op == PREPARE, b, log),
        PING => read_terms(&local.disk) == (b, b) && b != 0,
        _ => false,
    };
    if yes {
        local.contact = Instant::now();
    }
    let (high, accepted) = read_terms(&local.disk);
    let log = if yes && op == PREPARE {
        local.disk.log().to_vec()
    } else {
        vec![]
    };
    Response {
        yes,
        high,
        accepted,
        log,
    }
}

fn read_log(stream: &mut TcpStream) -> io::Result<Vec<u8>> {
    let mut len = [0; 4];
    stream.read_exact(&mut len)?;
    let n = word(&len) as usize;
    if n > MAX || n % ENTRY != 0 {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut b = vec![0; n];
    stream.read_exact(&mut b)?;
    Ok(b)
}
fn timeout(stream: &TcpStream, d: Duration) -> io::Result<()> {
    stream.set_read_timeout(Some(d))?;
    stream.set_write_timeout(Some(d))?;
    stream.set_nodelay(true)
}
fn serve(
    mut s: TcpStream,
    state: Shared,
    cluster: &[u8],
    tx: mpsc::Sender<Client>,
) -> io::Result<()> {
    timeout(&s, RPC)?;
    let mut h = [0; 9];
    s.read_exact(&mut h)?;
    let op = h[0];
    if matches!(op, STATUS | SUBMIT | GET) {
        let _ = tx.send((op, word(&h[1..5]), word(&h[5..9]), s));
        return Ok(());
    }
    let b = long(&h[1..]);
    let mut membership = vec![0; cluster.len()];
    s.read_exact(&mut membership)?;
    if membership != cluster || b == 0 || !matches!(op, PREPARE | ACCEPT | PING) {
        return Ok(());
    }
    let log = read_log(&mut s)?;
    if op != ACCEPT && !log.is_empty() {
        return Ok(());
    }
    let r = respond(&state, op, b, &log);
    let mut bytes = vec![u8::from(r.yes)];
    bytes.extend(r.high.to_be_bytes());
    bytes.extend(r.accepted.to_be_bytes());
    bytes.extend((r.log.len() as u32).to_be_bytes());
    bytes.extend(r.log);
    s.write_all(&bytes)
}
fn rpc(peer: SocketAddr, cluster: &[u8], op: u8, b: u64, log: &[u8]) -> io::Result<Response> {
    let mut s = TcpStream::connect_timeout(&peer, RPC)?;
    timeout(&s, RPC)?;
    let mut bytes = vec![op];
    bytes.extend(b.to_be_bytes());
    bytes.extend(cluster);
    bytes.extend((log.len() as u32).to_be_bytes());
    bytes.extend(log);
    s.write_all(&bytes)?;
    let mut h = [0; 17];
    s.read_exact(&mut h)?;
    Ok(Response {
        yes: h[0] == 1,
        high: long(&h[1..9]),
        accepted: long(&h[9..]),
        log: read_log(&mut s)?,
    })
}
fn majority(v: [bool; 3]) -> bool {
    quorum(v[0], v[1], v[2])
}
fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis()
        .try_into()
        .unwrap()
}

struct Node {
    me: usize,
    peers: Peers,
    cluster: Vec<u8>,
    state: Shared,
    observed: u64,
    leader: Option<u64>,
    rows: BTreeMap<u32, Record>,
    socket: UdpSocket,
    workers: Vec<SocketAddr>,
    lease: u64,
}

impl Node {
    fn remote(&mut self, i: usize, op: u8, b: u64, log: &[u8]) -> Option<Response> {
        let r = rpc(self.peers[i], &self.cluster, op, b, log).ok()?;
        self.observed = self.observed.max(r.high);
        Some(r)
    }
    // One proposal per globally unique ballot. A candidate must include
    // itself in both phases. Failed rounds never acknowledge or dispatch.
    fn round(&mut self, command: Option<Event>) -> bool {
        let high = read_terms(&self.state.lock().unwrap().disk).0;
        if command.is_some() && self.leader != Some(high) {
            self.leader = None;
            return false;
        }
        self.leader = None;
        let floor = self.observed.max(high);
        let b = (floor / 3 + 1)
            .checked_mul(3)
            .and_then(|n| n.checked_add(self.me as u64))
            .expect("ballot exhausted");
        let mine = respond(&self.state, PREPARE, b, &[]);
        if !mine.yes {
            return false;
        }
        let mut votes = [false; 3];
        votes[self.me] = true;
        let mut best = mine;
        for i in 0..3 {
            if i == self.me {
                continue;
            }
            if let Some(r) = self.remote(i, PREPARE, b, &[]) {
                if r.yes && r.high == b && r.accepted < b {
                    votes[i] = true;
                    if prefer(r.accepted, best.accepted) {
                        best = r;
                    }
                }
            }
        }
        if !majority(votes) {
            return false;
        }
        let mut log = best.log;
        let mut rows = replay(&log);
        let mut send = false;
        if let Some(cmd) = command {
            if log.len() + ENTRY > MAX {
                return false;
            }
            log.extend(frame(cmd));
            send = apply(&mut rows, cmd);
        }
        if !respond(&self.state, ACCEPT, b, &log).yes {
            return false;
        }
        #[cfg(replica_test)]
        if command.is_some() {
            cut("local");
        }
        let mut acks = [false; 3];
        acks[self.me] = true;
        for i in 0..3 {
            if i == self.me || !votes[i] {
                continue;
            }
            if let Some(r) = self.remote(i, ACCEPT, b, &log) {
                acks[i] = r.yes && r.high == b && r.accepted == b;
            }
        }
        if !majority(acks) {
            return false;
        }
        #[cfg(replica_test)]
        if command.is_some() {
            cut("chosen");
        }
        self.rows = rows;
        self.leader = Some(b);
        if let Some((id, _)) = command.filter(|_| send) {
            let r = self.rows[&id];
            let i = (u64::from(id) + u64::from(r.2) - 1) % self.workers.len() as u64;
            let _ = self
                .socket
                .send_to(&packet(false, id, r.1, r.2), self.workers[i as usize]);
        }
        true
    }
    fn heartbeat(&mut self) -> bool {
        let Some(b) = self.leader else { return false };
        let mut ok = [false; 3];
        ok[self.me] = respond(&self.state, PING, b, &[]).yes;
        let mut behind = false;
        for i in 0..3 {
            if i == self.me {
                continue;
            }
            if let Some(r) = self.remote(i, PING, b, &[]) {
                ok[i] = r.yes;
                behind |= !r.yes && r.high <= b;
            }
        }
        if !ok[self.me] || !majority(ok) || self.observed > b {
            self.leader = None;
            return false;
        }
        if behind {
            return self.round(None);
        }
        true
    }
    fn client(&mut self, (op, id, v, mut s): Client) {
        let msg = if op == STATUS {
            let g = self.state.lock().unwrap();
            let (high, last) = read_terms(&g.disk);
            let leader = self.leader == Some(high);
            format!(
                "{} {high} {last} {}",
                if leader { "leader" } else { "follower" },
                g.disk.log().len() / ENTRY
            )
        } else if self.leader.is_none()
            || (if op == SUBMIT {
                !self.round(Some((id, (0, v, 0, 0, 0))))
            } else {
                !self.heartbeat()
            })
        {
            "NO_QUORUM".into()
        } else if let Some(row) = self.rows.get(&id) {
            format!("OK {id} {} {} {}", row.1, row.2, row.4)
        } else {
            "ABSENT".into()
        };
        let _ = writeln!(s, "{msg}");
    }
    fn tick(&mut self) {
        if self.leader.is_none() || self.workers.is_empty() {
            return;
        }
        let mut buf = [0; 17];
        for _ in 0..32 {
            let Ok((len, peer)) = self.socket.recv_from(&mut buf) else {
                break;
            };
            if !self.workers.contains(&peer) {
                continue;
            }
            if let Some((id, v, t)) = decode(&buf[..len], true) {
                let cmd = (2, v, t, now(), 0);
                if let Some(&r) = self.rows.get(&id) {
                    if !r.4 && durable::transition(r, cmd).0 .4 {
                        self.round(Some((id, cmd)));
                        return;
                    }
                }
            }
        }
        let time = now();
        if let Some((&id, r)) = self
            .rows
            .iter()
            .find(|(_, r)| !r.4 && r.3 <= time && r.2 < u32::MAX)
        {
            self.round(Some((
                id,
                (1, 0, r.2 + 1, time, time.checked_add(self.lease).unwrap()),
            )));
        }
    }
}
#[cfg(replica_test)]
fn cut(stage: &str) {
    if std::env::var("REPLICA_CUT").as_deref() == Ok(stage) {
        std::process::exit(86);
    }
}

fn addresses(s: &str) -> Vec<SocketAddr> {
    s.split(',').map(|v| v.parse().unwrap()).collect()
}
fn group(s: &str) -> Peers {
    let p: Peers = addresses(s).try_into().expect("three peers");
    assert!(p[0] != p[1] && p[0] != p[2] && p[1] != p[2]);
    assert!(p.iter().all(|a| a.port() != 0 && !a.ip().is_unspecified()));
    p
}
fn main() -> io::Result<()> {
    let a: Vec<_> = env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("status" | "get" | "submit") => {
            let op = match a[1].as_str() {
                "get" => GET,
                "submit" => SUBMIT,
                _ => STATUS,
            };
            assert_eq!(
                a.len(),
                match op {
                    GET => 4,
                    SUBMIT => 5,
                    _ => 3,
                }
            );
            let mut s = TcpStream::connect_timeout(&a[2].parse().unwrap(), Duration::from_secs(2))?;
            timeout(&s, Duration::from_secs(5))?;
            let mut b = vec![op];
            for i in 3..5 {
                b.extend(
                    a.get(i)
                        .map(|x| x.parse::<u32>().unwrap())
                        .unwrap_or(0)
                        .to_be_bytes(),
                );
            }
            s.write_all(&b)?;
            let mut out = String::new();
            s.read_to_string(&mut out)?;
            if !out.ends_with('\n') {
                return Err(io::ErrorKind::UnexpectedEof.into());
            }
            print!("{out}");
            if out.starts_with("NO_QUORUM") {
                std::process::exit(3);
            }
            Ok(())
        }
        Some("worker") => {
            let peers = group(&a[3]);
            let socket = UdpSocket::bind(&a[2])?;
            let mut buf = [0; 17];
            loop {
                let (n, source) = socket.recv_from(&mut buf)?;
                if peers.contains(&source) {
                    if let Some(req) = decode(&buf[..n], false) {
                        let (id, v, t) = durable::respond(req);
                        let _ = socket.send_to(&packet(true, id, v, t), source);
                    }
                }
            }
        }
        Some("init" | "serve") => {
            let me = a[2].parse::<usize>().unwrap();
            let peers = group(&a[3]);
            let root = PathBuf::from(&a[4]);
            let cluster = format!("v1|{peers:?}|").into_bytes();
            assert!(me < 3);
            let identity = [cluster.clone(), vec![me as u8]].concat();
            if a[1] == "init" {
                fs::create_dir(&root)?;
                Store::open(root.clone(), identity);
                fs::File::open(root.canonicalize()?.parent().unwrap())?.sync_all()?;
                return Ok(());
            }
            assert!(root.join("vote").is_file(), "missing voter state");
            let workers = a.get(5).map(|x| addresses(x)).unwrap_or_default();
            let lease = a.get(6).map(|v| v.parse().unwrap()).unwrap_or(2000);
            assert!(lease > 0);
            let state = Arc::new(Mutex::new(Local {
                disk: Store::open(root, identity),
                contact: Instant::now(),
            }));
            let socket = UdpSocket::bind(peers[me])?;
            socket.set_nonblocking(true)?;
            let (tx, rx) = mpsc::channel();
            let listener = TcpListener::bind(peers[me])?;
            let shared = state.clone();
            let membership = cluster.clone();
            thread::spawn(move || {
                for s in listener.incoming().flatten() {
                    let local = shared.clone();
                    let sender = tx.clone();
                    let cfg = membership.clone();
                    thread::spawn(move || {
                        let _ = serve(s, local, &cfg, sender);
                    });
                }
            });
            let mut node = Node {
                me,
                peers,
                cluster,
                state,
                observed: 0,
                leader: None,
                rows: BTreeMap::new(),
                socket,
                workers,
                lease,
            };
            let mut pulse = Instant::now();
            let timeout = Duration::from_millis(650 + 300 * me as u64);
            loop {
                let (high, elapsed) = {
                    let s = node.state.lock().unwrap();
                    (read_terms(&s.disk).0, s.contact.elapsed())
                };
                if node.leader.is_some_and(|b| b != high) {
                    node.leader = None;
                }
                if node.leader.is_some() {
                    if pulse.elapsed() >= Duration::from_millis(130) {
                        node.heartbeat();
                        pulse = Instant::now();
                    }
                    node.tick();
                } else if elapsed >= timeout {
                    node.round(None);
                    pulse = Instant::now();
                }
                if let Ok(request) = rx.recv_timeout(Duration::from_millis(12)) {
                    node.client(request);
                }
            }
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "see examples/replicated-pool/README.md",
        )),
    }
}
