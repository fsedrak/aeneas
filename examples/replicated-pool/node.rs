//! Three durable voters, one candidate loop per process. The TCP peer
//! network and client endpoint must be trusted and isolated.
use crate::durable::{self, Record};
use crate::port::{receive, transmit};
use crate::storage::{read_terms, Store, ENTRY, MAX};
use crate::{adapters, framing, retry, wire};
use crate::{prefer, quorum, vote};
use std::{
    collections::BTreeMap,
    env, fs, io,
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

fn packet(reply: bool, id: u32, value: u32, epoch: u32) -> [u8; 16] {
    wire::packet(
        if reply { 0x41523031 } else { 0x41513031 },
        id,
        value,
        epoch,
    )
}
fn decode(bytes: &[u8], reply: bool) -> Option<(u32, u32, u32)> {
    let (magic, id, value, epoch) = wire::unpacket(bytes.try_into().ok()?);
    wire::valid_worker(reply, magic, epoch).then_some((id, value, epoch))
}
fn frame((id, (op, v, t, n, d)): Event) -> Vec<u8> {
    let mut bytes = wire::job(id, op, v, t).to_vec();
    bytes.extend(wire::times(n, d));
    bytes
}
fn event(bytes: &[u8]) -> Event {
    let (id, op, v, t) = wire::unjob(bytes[..13].try_into().unwrap());
    let (n, d) = wire::untimes(bytes[13..].try_into().unwrap());
    (id, (op, v, t, n, d))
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
    let (h, l) = read_terms(&local.disk);
    let (change, prepare, pong) = wire::action(op, b, h, l);
    let yes = if change {
        vote(&mut local.disk, prepare, b, log)
    } else {
        pong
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

fn invalid() -> io::Error {
    io::ErrorKind::InvalidData.into()
}
fn valid_body(body: &[u8], n: u32) -> bool {
    framing::payload(body, n) && crate::storage::valid_log(body)
}
fn peer_identity(cluster: &[u8], i: usize) -> Vec<u8> {
    let mut id = cluster.to_vec();
    id.push(i as u8);
    id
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
    let bytes = receive(&mut s, 13 + cluster.len() + MAX)?;
    if framing::client(&bytes) {
        let (op, id, v) = wire::unclient(bytes.as_slice().try_into().map_err(|_| invalid())?);
        if !matches!(op, STATUS | SUBMIT | GET) {
            return Err(invalid());
        }
        let _ = tx.send((op, id, v, s));
        return Ok(());
    }
    let (head, len, log) = framing::request(&bytes, cluster).ok_or_else(invalid)?;
    let (op, b) = wire::unrequest(head.try_into().map_err(|_| invalid())?);
    let n = wire::unlength(len.try_into().map_err(|_| invalid())?).0;
    if !valid_body(log, n) {
        return Err(invalid());
    }
    let mut ctx = Inbound {
        stream: s,
        state,
        op,
        b,
        log,
        request: &bytes,
        response: None,
        result: Err(invalid()),
    };
    handle_rpc(&mut ctx);
    ctx.result
}

struct Inbound<'a> {
    stream: TcpStream,
    state: Shared,
    op: u8,
    b: u64,
    log: &'a [u8],
    request: &'a [u8],
    response: Option<Response>,
    result: io::Result<()>,
}
fn admitted(c: &mut Inbound) -> bool {
    wire::route(c.op, c.b, true, c.log.is_empty())
}
fn process_vote(c: &mut Inbound) {
    c.response = Some(respond(&c.state, c.op, c.b, c.log));
}
fn send_reply(c: &mut Inbound) {
    let r = c.response.take().unwrap();
    let head = wire::response(u8::from(r.yes), r.high, r.accepted, r.log.len() as u32);
    let bytes = framing::encode_reply(c.request, &head, &r.log);
    c.result = transmit(&mut c.stream, &bytes);
}
fn handle_rpc(c: &mut Inbound) {
    if admitted(c) {
        process_vote(c);
        send_reply(c);
    }
}

struct Outbound {
    stream: TcpStream,
    op: u8,
    b: u64,
    sent: Vec<u8>,
    head: [u8; 21],
    body: Vec<u8>,
    result: io::Result<Response>,
}
fn send_request(c: &mut Outbound) -> bool {
    transmit(&mut c.stream, &c.sent).is_ok()
}
fn receive_reply(c: &mut Outbound) -> bool {
    let Ok(bytes) = receive(&mut c.stream, c.sent.len() + 21 + MAX) else {
        return false;
    };
    let Some((head, body)) = framing::reply(&bytes, &c.sent) else {
        return false;
    };
    c.head.copy_from_slice(head);
    c.body = body.to_vec();
    true
}
fn valid_header(c: &mut Outbound) -> bool {
    let (ack, h, l, n) = wire::unresponse(c.head);
    wire::valid_reply(c.op, c.b, ack, h, l, n == 0) && valid_body(&c.body, n)
}
fn read_payload(c: &mut Outbound) {
    let (ack, high, accepted, _) = wire::unresponse(c.head);
    c.result = Ok(Response {
        yes: ack == 1,
        high,
        accepted,
        log: std::mem::take(&mut c.body),
    });
}
fn exchange(c: &mut Outbound) {
    if send_request(c) {
        if receive_reply(c) {
            if valid_header(c) {
                read_payload(c);
            }
        }
    }
}
fn rpc(peer: SocketAddr, cluster: &[u8], op: u8, b: u64, log: &[u8]) -> io::Result<Response> {
    let stream = TcpStream::connect_timeout(&peer, RPC)?;
    timeout(&stream, RPC)?;
    let sent = framing::encode_request(
        &wire::request(op, b),
        cluster,
        &wire::length(log.len() as u32),
        log,
    );
    let mut ctx = Outbound {
        stream,
        op,
        b,
        sent,
        body: Vec::new(),
        head: [0; 21],
        result: Err(invalid()),
    };
    exchange(&mut ctx);
    ctx.result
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
        let r = rpc(self.peers[i], &peer_identity(&self.cluster, i), op, b, log).ok()?;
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
        let mut r = Round {
            node: self,
            b,
            command,
            best: mine,
            votes: [false; 3],
            acks: [false; 3],
            cursor: 0,
            send: false,
            rows: BTreeMap::new(),
            committed: false,
        };
        r.votes[r.node.me] = true;
        campaign(&mut r);
        r.committed
    }
    fn publish(&mut self, b: u64, command: Option<Event>, rows: BTreeMap<u32, Record>, send: bool) {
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
    }
    fn heartbeat(&mut self) -> bool {
        let Some(b) = self.leader else { return false };
        let mut beat = Beat {
            node: self,
            b,
            ok: [false; 3],
            behind: false,
            cursor: 0,
        };
        heartbeat_loop(&mut beat);
        let Beat { ok, behind, .. } = beat;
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
        } else {
            let mut req = Request {
                node: self,
                id,
                v,
                op,
                result: "NO_QUORUM".into(),
            };
            transact(&mut req);
            req.result
        };
        let _ = transmit(&mut s, format!("{msg}\n").as_bytes());
    }
    fn tick(&mut self) {
        if self.leader.is_none() || self.workers.is_empty() {
            return;
        }
        let mut inbox = Inbox {
            node: self,
            left: 32,
            cmd: None,
        };
        inbox_loop(&mut inbox);
        if inbox.cmd.is_some() {
            return;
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
fn client_rpc(addr: SocketAddr, packet: &[u8]) -> io::Result<String> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(2))?;
    timeout(&s, Duration::from_secs(5))?;
    transmit(&mut s, packet)?;
    let out = String::from_utf8(receive(&mut s, 256)?).map_err(|_| invalid())?;
    if !out.ends_with('\n') || out.lines().count() != 1 {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(out)
}

struct Routes(Peers);
impl retry::Exchange for Routes {
    fn attempt(&mut self, peer: u8, key: u32, submit: Option<u32>) -> retry::Reply {
        if peer == 2 {
            thread::sleep(Duration::from_millis(60));
        }
        let op = if submit.is_some() { SUBMIT } else { GET };
        let bytes = wire::client(op, key, submit.unwrap_or(0));
        let Ok(out) = client_rpc(self.0[peer as usize], &bytes) else {
            return retry::Reply::Pending;
        };
        if out == "ABSENT\n" {
            return retry::Reply::Absent;
        }
        let mut fields = out.trim_end_matches('\n').split(' ');
        if let (Some("OK"), Some(i), Some(v), Some(t), Some(done), None) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) {
            if let (Ok(id), Ok(val), Ok(token), Ok(flag)) =
                (i.parse(), v.parse(), t.parse(), done.parse())
            {
                return retry::Reply::Found(id, val, token, flag);
            }
        }
        retry::Reply::Pending
    }
}

pub fn start() -> io::Result<()> {
    let a: Vec<_> = env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("retry-get" | "retry-submit") => {
            let write = a[1] == "retry-submit";
            assert_eq!(a.len(), if write { 5 } else { 4 });
            let key = a[3].parse().unwrap();
            let value = write.then(|| a[4].parse().unwrap());
            match retry::run(&mut Routes(group(&a[2])), key, value) {
                retry::Output::Stored(id, v) => println!("STORED {id} {v}"),
                retry::Output::Absent => println!("ABSENT"),
                retry::Output::Row(id, v, t, d) => println!("OK {id} {v} {t} {d}"),
            }
            Ok(())
        }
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
            let arg = |i: usize| a.get(i).map(|x| x.parse::<u32>().unwrap()).unwrap_or(0);
            let out = client_rpc(a[2].parse().unwrap(), &wire::client(op, arg(3), arg(4)))?;
            print!("{out}");
            if out.starts_with("NO_QUORUM") {
                std::process::exit(3);
            }
            Ok(())
        }
        Some("worker") => {
            let peers = group(&a[3]);
            let socket = UdpSocket::bind(&a[2])?;
            worker_loop(&mut Worker {
                socket,
                peers,
                buf: [0; 17],
                pending: None,
            })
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
            // Disk identity remains v1. Only the TCP protocol changes.
            let cluster = format!("v2|{peers:?}|").into_bytes();
            let membership = peer_identity(&cluster, me);
            thread::spawn(move || {
                listen_loop(&mut Listener {
                    listener,
                    shared,
                    tx,
                    membership,
                    pending: None,
                })
            });
            let node = Node {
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
            election_loop(&mut Driver {
                node,
                rx,
                pulse: Instant::now(),
                timeout: Duration::from_millis(650 + 300 * me as u64),
            })
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "see examples/replicated-pool/README.md",
        )),
    }
}

// Each loop has one mutable I/O context. Guards consume the result of
// the immediately preceding operation on that same context.
struct Listener {
    listener: TcpListener,
    shared: Shared,
    tx: mpsc::Sender<Client>,
    membership: Vec<u8>,
    pending: Option<TcpStream>,
}
fn receive_tcp(l: &mut Listener) -> bool {
    l.pending = l.listener.accept().ok().map(|v| v.0);
    l.pending.is_some()
}
fn dispatch(l: &mut Listener) {
    let s = l.pending.take().unwrap();
    let local = l.shared.clone();
    let sender = l.tx.clone();
    let cfg = l.membership.clone();
    thread::spawn(move || {
        let _ = serve(s, local, &cfg, sender);
    });
}
fn listen_loop(l: &mut Listener) -> ! {
    loop {
        if receive_tcp(l) {
            dispatch(l);
        }
    }
}
struct Worker {
    socket: UdpSocket,
    peers: Peers,
    buf: [u8; 17],
    pending: Option<(SocketAddr, (u32, u32, u32))>,
}
fn receive_udp(w: &mut Worker) -> bool {
    let Ok((n, source)) = w.socket.recv_from(&mut w.buf) else {
        return false;
    };
    if !adapters::datagram(n, w.peers.contains(&source)) {
        return false;
    }
    w.pending = decode(&w.buf[..n], false).map(|req| (source, req));
    w.pending.is_some()
}
fn reply_udp(w: &mut Worker) {
    let (source, req) = w.pending.take().unwrap();
    let (id, v, t) = durable::respond(req);
    let _ = w.socket.send_to(&packet(true, id, v, t), source);
}
fn worker_loop(w: &mut Worker) -> ! {
    loop {
        if receive_udp(w) {
            reply_udp(w);
        }
    }
}

struct Driver {
    node: Node,
    rx: mpsc::Receiver<Client>,
    pulse: Instant,
    timeout: Duration,
}
fn refresh(d: &mut Driver) -> bool {
    let high = read_terms(&d.node.state.lock().unwrap().disk).0;
    if d.node.leader != Some(high) {
        d.node.leader = None;
    }
    d.node.leader.is_some()
}
fn expired(d: &mut Driver) -> bool {
    d.node.state.lock().unwrap().contact.elapsed() >= d.timeout
}
fn elect(d: &mut Driver) {
    d.node.round(None);
    d.pulse = Instant::now();
}
fn pulse(d: &mut Driver) {
    if d.pulse.elapsed() >= Duration::from_millis(130) {
        d.node.heartbeat();
        d.pulse = Instant::now();
    }
}
fn jobs(d: &mut Driver) {
    d.node.tick();
}
fn clients(d: &mut Driver) {
    if let Ok(request) = d.rx.recv_timeout(Duration::from_millis(12)) {
        d.node.client(request);
    }
}
fn election_loop(d: &mut Driver) -> ! {
    loop {
        if refresh(d) {
            pulse(d);
            jobs(d);
        } else if expired(d) {
            elect(d);
        }
        clients(d);
    }
}

struct Round<'a> {
    node: &'a mut Node,
    b: u64,
    command: Option<Event>,
    best: Response,
    votes: [bool; 3],
    acks: [bool; 3],
    cursor: usize,
    send: bool,
    rows: BTreeMap<u32, Record>,
    committed: bool,
}
fn more(r: &mut Round) -> bool {
    r.cursor < 3
}
fn prepare_peer(r: &mut Round) {
    let i = r.cursor;
    r.cursor += 1;
    if i == r.node.me {
        return;
    }
    if let Some(v) = r.node.remote(i, PREPARE, r.b, &[]) {
        if v.yes && v.high == r.b && v.accepted < r.b {
            r.votes[i] = true;
            if prefer(v.accepted, r.best.accepted) {
                r.best = v;
            }
        }
    }
}
fn promises(r: &mut Round) -> bool {
    majority(r.votes)
}
fn local_accept(r: &mut Round) -> bool {
    let log = &mut r.best.log;
    r.rows = replay(log);
    if let Some(cmd) = r.command {
        if log.len() + ENTRY > MAX {
            return false;
        }
        log.extend(frame(cmd));
        r.send = apply(&mut r.rows, cmd);
    }
    if !respond(&r.node.state, ACCEPT, r.b, log).yes {
        return false;
    }
    #[cfg(replica_test)]
    if r.command.is_some() {
        cut("local");
    }
    r.acks[r.node.me] = true;
    r.cursor = 0;
    true
}
fn accept_peer(r: &mut Round) {
    let i = r.cursor;
    r.cursor += 1;
    if i == r.node.me || !r.votes[i] {
        return;
    }
    if let Some(v) = r.node.remote(i, ACCEPT, r.b, &r.best.log) {
        r.acks[i] = v.yes && v.high == r.b && v.accepted == r.b;
    }
}
fn accepted(r: &mut Round) -> bool {
    majority(r.acks)
}
fn install(r: &mut Round) {
    r.node
        .publish(r.b, r.command, std::mem::take(&mut r.rows), r.send);
    r.committed = true;
}
fn prepare_loop(r: &mut Round) {
    while more(r) {
        prepare_peer(r);
    }
}
fn accept_loop(r: &mut Round) {
    while more(r) {
        accept_peer(r);
    }
}
fn campaign(r: &mut Round) {
    prepare_loop(r);
    if promises(r) {
        if local_accept(r) {
            accept_loop(r);
            if accepted(r) {
                install(r);
            }
        }
    }
}

struct Request<'a> {
    node: &'a mut Node,
    id: u32,
    v: u32,
    op: u8,
    result: String,
}
fn serving(q: &mut Request) -> bool {
    q.node.leader.is_some()
}
fn writing(q: &mut Request) -> bool {
    q.op == SUBMIT
}
fn submit_round(q: &mut Request) -> bool {
    q.node.round(Some((q.id, (0, q.v, 0, 0, 0))))
}
fn read_round(q: &mut Request) -> bool {
    q.node.round(None)
}
fn answer_client(q: &mut Request) {
    q.result = if let Some(row) = q.node.rows.get(&q.id) {
        format!("OK {} {} {} {}", q.id, row.1, row.2, row.4)
    } else {
        "ABSENT".into()
    };
}
fn transact(q: &mut Request) {
    if serving(q) {
        if writing(q) {
            if submit_round(q) {
                answer_client(q);
            }
        } else if read_round(q) {
            answer_client(q);
        }
    }
}

struct Beat<'a> {
    node: &'a mut Node,
    b: u64,
    ok: [bool; 3],
    behind: bool,
    cursor: usize,
}
fn more_peers(h: &mut Beat) -> bool {
    h.cursor < 3
}
fn ping(h: &mut Beat) {
    let i = h.cursor;
    h.cursor += 1;
    if i == h.node.me {
        h.ok[i] = respond(&h.node.state, PING, h.b, &[]).yes;
    } else if let Some(r) = h.node.remote(i, PING, h.b, &[]) {
        h.ok[i] = r.yes;
        h.behind |= !r.yes && r.high <= h.b;
    }
}
fn heartbeat_loop(h: &mut Beat) {
    while more_peers(h) {
        ping(h);
    }
}

struct Inbox<'a> {
    node: &'a mut Node,
    left: usize,
    cmd: Option<Event>,
}
fn receive_result(t: &mut Inbox) -> bool {
    if t.left == 0 {
        return false;
    }
    t.left -= 1;
    let mut buf = [0; 17];
    let Ok((len, peer)) = t.node.socket.recv_from(&mut buf) else {
        return false;
    };
    t.cmd = None;
    if adapters::datagram(len, t.node.workers.contains(&peer)) {
        if let Some((id, v, token)) = decode(&buf[..len], true) {
            let cmd = (2, v, token, now(), 0);
            if let Some(&r) = t.node.rows.get(&id) {
                if !r.4 && durable::transition(r, cmd).0 .4 {
                    t.cmd = Some((id, cmd));
                }
            }
        }
    }
    true
}
fn current_result(t: &mut Inbox) -> bool {
    t.cmd.is_some()
}
fn commit_result(t: &mut Inbox) {
    t.node.round(t.cmd);
}
fn inbox_loop(t: &mut Inbox) {
    while receive_result(t) {
        if current_result(t) {
            commit_result(t);
            break;
        }
    }
}
