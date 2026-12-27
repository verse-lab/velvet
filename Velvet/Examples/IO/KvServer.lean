import Velvet.Examples.IO.Tcp

/-!
# Verified Stateful Key-Value TCP Server (Mini-Redis)

Handles `SET <k> <v>`, `GET <k>`, `DEL <k>`, and invalid commands over `Std.Internal.UV.TCP`.

Verified guarantee (`kvServer_run_io`):
In Lean's `IO` model, `kvServer fuel` finishes with every `send` answering according to the
full history of prior `SET`/`DEL` commands (`Every KvRule`), its returned store matching
`replayStore gh`, and no open sockets left behind.
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.KvServer
open Tcp

/-! ## Pure command parser and reference KV store -/

abbrev Store := List (String × String)

inductive Cmd where
  | set (k v : String)
  | get (k : String)
  | del (k : String)
  | invalid

def parseCmd (raw : ByteArray) : Cmd :=
  match String.fromUTF8? raw with
  | none => .invalid
  | some text =>
    let line := text.trimAscii.toString
    match line.splitOn " " with
    | ["SET", k, v] => .set k v
    | ["GET", k]    => .get k
    | ["DEL", k]    => .del k
    | _             => .invalid

def stepStore (st : Store) (raw : ByteArray) : ByteArray × Store :=
  match parseCmd raw with
  | .set k v => ("OK\n".toUTF8, (k, v) :: st.filter (·.1 ≠ k))
  | .get k   =>
      match st.lookup k with
      | some v => (s!"VALUE {v}\n".toUTF8, st)
      | none   => ("NOT_FOUND\n".toUTF8, st)
  | .del k   => ("OK\n".toUTF8, st.filter (·.1 ≠ k))
  | .invalid => ("ERR\n".toUTF8, st)

/-- Pure reference replay of the KV store from the full TCP event trace `h`. -/
@[simp, grind =] def evStep (st : Store) : TcpEv → Store
  | .accept _           => st
  | .recv _ (.data raw) => (stepStore st raw).2
  | .recv _ .closed     => st
  | .recv _ .failed     => st
  | .send _ _ _         => st
  | .close _            => st

def replayStore (h : List TcpEv) : Store :=
  h.foldl evStep []

@[simp, grind =] theorem replayStore_nil : replayStore [] = [] := rfl
@[simp, grind =] theorem replayStore_append (h : List TcpEv) (e : TcpEv) :
    replayStore (h ++ [e]) = evStep (replayStore h) e := by
  simp [replayStore, List.foldl_append]

/-! ## Per-event linearizability rule -/

def NoneOpen (h : List TcpEv) : Prop := ∀ c, connState h c ≠ .open
attribute [local grind] NoneOpen

@[simp, grind =] def KvRule (h : List TcpEv) : TcpEv → Prop
  | .accept _      => NoneOpen h
  | .recv c _      => h.getLast? = some (.accept (.ok c))
  | .send c resp _ => ∃ h₀ raw, h = h₀ ++ [.accept (.ok c), .recv c (.data raw)] ∧
      resp = (stepStore (replayStore h₀) raw).1
  | .close c       => ∀ raw, h.getLast? ≠ some (.recv c (.data raw))

/-! ## Verified stateful server -/

method kvStep (store : Store) returns (store' : Store) in EffectfulProg tcp
  requires (h : List TcpEv) => Every KvRule h ∧ NoneOpen h ∧ store = replayStore h
  signals False
  ensures replies    : (fun h : List TcpEv => Every KvRule h)
  ensures consistent : (fun h : List TcpEv => store' = replayStore h)
  ensures clean      : (fun h : List TcpEv => NoneOpen h)
do
  match ← call .accept with
  | .error _ => return store
  | .ok c =>
    match ← call (.recv c) with
    | .data raw =>
      let res := stepStore store raw
      let _ ← call (.send c res.1)
      call (.close c)
      return res.2
    | .closed =>
      call (.close c)
      return store
    | .failed =>
      call (.close c)
      return store

prove_correct kvStep by
  velvet_vcgen [kvStep] with finish (ematch := 10)

method kvServer (fuel : Nat) returns (finalStore : Store) in EffectfulProg tcp
  requires (h : List TcpEv) => h = []
  signals False
  ensures replies    : (fun h : List TcpEv => Every KvRule h)
  ensures consistent : (fun h : List TcpEv => finalStore = replayStore h)
  ensures clean      : (fun h : List TcpEv => NoneOpen h)
do
  let mut store : Store := []
  let mut rem : Nat := fuel
  while rem > 0
    invariant consistent : (fun h : List TcpEv => Every KvRule h ∧ NoneOpen h ∧ store = replayStore h)
    decreasing remaining : rem
  do
    store ← kvStep store
    rem := rem - 1
  return store

prove_correct kvServer by
  velvet_vcgen [kvServer] with finish (ematch := 10)

theorem kvServer_run_io (listener : Std.Internal.UV.TCP.Socket) (fuel : Nat) (w : Void IO.RealWorld) :
    ∃ finalStore gh s w',
      (run (realTcp listener) (kvServer fuel)).run (Ghost.mk [], (realTcp listener).init) w =
        .ok (finalStore, gh, s) w' ∧
      Every KvRule gh.reveal ∧ finalStore = replayStore gh.reveal ∧ NoneOpen gh.reveal := by
  simpa [Named.mk_eq] using runIO_total (realTcp listener) (kvServer.spec fuel) (by simp [Named.mk_eq]) w

/-! ## Real executable TCP entrypoint -/

open Std.Internal.UV.TCP Std.Net in
def serveKv (port : UInt16) (fuel : Nat := 100000) : IO Unit := do
  let listener ← Socket.new
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 16
  IO.eprintln s!"verified Velvet KV server (fuel={fuel}) listening on http://127.0.0.1:{port}"
  let _ ← execIO (realTcp listener) (kvServer fuel)

end Velvet.Examples.IO.KvServer
