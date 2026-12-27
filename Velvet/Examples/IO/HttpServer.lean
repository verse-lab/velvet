import Velvet.Examples.IO.Tcp

/-!
# Verified HTTP Web Server (`fuelHttpServer` & `unboundedHttpServer`)

Serves `GET /hello` (`200 hi\n`), `GET /` (`200 hello velvet!\n`), invalid UTF-8 (`400`),
and everything else (`404`) over `Std.Internal.UV.TCP`.

Verified guarantees:
- `fuelHttpServer_run_io`: in Lean's `IO` model, handles `fuel` connections and finishes with
  every `send` matching `route req` and no open sockets left behind.
- `unboundedHttpServer_every_send_matches_route` & `unboundedHttpServer_safe_sockets`:
  on the unbounded server's program tree, every `send` ever reached matches `route req`
  and every syscall touches only open sockets.
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.HttpServer
open Tcp

/-! ## Pure HTTP routing -/

def httpResp (status body : String) : ByteArray :=
  s!"HTTP/1.1 {status}\r\nContent-Type: text/plain\r\nContent-Length: {body.utf8ByteSize}\r\nConnection: close\r\n\r\n{body}".toUTF8

def route (raw : ByteArray) : ByteArray :=
  match String.fromUTF8? raw with
  | none => httpResp "400 Bad Request" "bad request\n"
  | some s =>
    if s.startsWith "GET /hello " || s.startsWith "GET /hello\r\n" then
      httpResp "200 OK" "hi\n"
    else if s.startsWith "GET / " || s.startsWith "GET /\r\n" then
      httpResp "200 OK" "hello velvet!\n"
    else
      httpResp "404 Not Found" "not found\n"

/-! ## Per-event HTTP trace rule -/

def NoneOpen (h : List TcpEv) : Prop := ∀ c, connState h c ≠ .open
attribute [local grind] NoneOpen

@[simp, grind =] def HttpRule (h : List TcpEv) : TcpEv → Prop
  | .accept _      => NoneOpen h
  | .recv c _      => h.getLast? = some (.accept (.ok c))
  | .send c resp _ => ∃ h₀ req, h = h₀ ++ [.accept (.ok c), .recv c (.data req)] ∧ resp = route req
  | .close c       => ∀ req, h.getLast? ≠ some (.recv c (.data req))

abbrev Http := Maintaining (Every HttpRule) tcp

/-! ## Shared per-connection step -/

method httpStep returns (r : Unit) in Http
  requires (h : List TcpEv) => Every HttpRule h ∧ NoneOpen h
  signals False
  ensures routed : (fun h : List TcpEv => Every HttpRule h)
  ensures clean  : (fun h : List TcpEv => NoneOpen h)
do
  match ← call .accept with
  | .error _ => pure ()
  | .ok c =>
    match ← call (.recv c) with
    | .data req =>
      let _ ← call (.send c (route req))
      call (.close c)
    | .closed => call (.close c)
    | .failed => call (.close c)

prove_correct httpStep by
  velvet_vcgen [httpStep] with finish (ematch := 10)

/-! ## 1. Fuel-bounded server (`signals False`) -/

method fuelHttpServer (fuel : Nat) returns (r : Unit) in Http
  requires (h : List TcpEv) => h = []
  signals False
  ensures routed : (fun h : List TcpEv => Every HttpRule h)
  ensures clean  : (fun h : List TcpEv => NoneOpen h)
do
  let mut rem : Nat := fuel
  while rem > 0
    invariant serving : (fun h : List TcpEv => Every HttpRule h ∧ NoneOpen h)
    decreasing remaining : rem
  do
    httpStep
    rem := rem - 1

prove_correct fuelHttpServer by
  velvet_vcgen [fuelHttpServer] with finish (ematch := 10)

theorem fuelHttpServer_run_io (listener : Std.Internal.UV.TCP.Socket) (fuel : Nat) (w : Void IO.RealWorld) :
    ∃ a gh s w',
      (run (realTcp listener) (fuelHttpServer fuel)).run (Ghost.mk [], (realTcp listener).init) w = .ok (a, gh, s) w' ∧
      Every HttpRule gh.reveal ∧ NoneOpen gh.reveal := by
  simpa [Named.mk_eq] using runIO_total (realTcp listener) (fuelHttpServer.spec fuel) (by simp [Named.mk_eq]) w

/-! ## 2. Unbounded server (`signals True` + `Always`) -/

set_option velvet.semantics.termination "partial" in
method unboundedHttpServer returns (r : Unit) in Http
  requires (h : List TcpEv) => h = []
  signals True
  ensures (h : List TcpEv) => False
do
  while true
    invariant serving : (fun h : List TcpEv => Every HttpRule h ∧ NoneOpen h)
  do
    httpStep

prove_correct unboundedHttpServer by
  velvet_vcgen [unboundedHttpServer] with finish (ematch := 10)

theorem unboundedHttpServer_always : Always (Every HttpRule) Unit unboundedHttpServer [] :=
  Always.of_triple unboundedHttpServer.spec [] (by simp [Named.mk_eq])

theorem unboundedHttpServer_always_valid {y h'} (hr : Reaches unboundedHttpServer [] y h') :
    Every HttpRule h' :=
  unboundedHttpServer_always.inv_of_reaches (by simp) hr

theorem unboundedHttpServer_safe_sockets {β : Type} {o : TcpOp β} {k h'}
    (hr : Reaches unboundedHttpServer [] (.vis (.call o) k) h') : tcp.pre h' o :=
  unboundedHttpServer_always.pre_of_reaches hr

theorem unboundedHttpServer_every_send_matches_route {c : Nat} {resp : ByteArray} {k h'}
    (hr : Reaches unboundedHttpServer [] (.vis (.call (.send c resp)) k) h') :
    ∃ h₀ req, h' = h₀ ++ [.accept (.ok c), .recv c (.data req)] ∧ resp = route req := by
  have h := unboundedHttpServer_always_valid (hr.trans (.call (.send c resp) k h' true (by simp) (.here _ _)))
  simpa using h h' (.send c resp true) [] rfl

/-! ## Real executable TCP entrypoints -/

open Std.Internal.UV.TCP Std.Net in
def serveHttpFuel (port : UInt16) (fuel : Nat := 100000) : IO Unit := do
  let listener ← Socket.new
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 16
  IO.eprintln s!"verified Velvet HTTP server (fuel={fuel}) listening on http://127.0.0.1:{port}"
  execIO (realTcp listener) (fuelHttpServer fuel)

open Std.Internal.UV.TCP Std.Net in
def serveHttp (port : UInt16) : IO Unit := do
  let listener ← Socket.new
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 16
  IO.eprintln s!"verified Velvet unbounded HTTP server listening on http://127.0.0.1:{port}"
  execIO (realTcp listener) unboundedHttpServer

end Velvet.Examples.IO.HttpServer
