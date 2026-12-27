import Velvet.Examples.IO.Tcp
import Velvet.Examples.IO.Sys

/-!
# Verified Multi-Interface Static File HTTP Server (`tcp.sum sys`)

Combines `tcp` and `sys` via `EffectSpec.sum` and `Handler.sumIO` without modifying either.
Serves `GET /<safe-filename>` from `root/` (reading up to `maxChunks` chunks to EOF, returning
`413` if exceeded, `404` if missing, `500` on read error, `400` on invalid UTF-8 or unsafe paths).

Verified guarantee (`staticFileServer_run_io`):
In Lean's `IO` model, `staticFileServer root fuel` finishes with every `openF` targeting a
validated safe filename under `root` (`Every (SafeOpen root)`), no file descriptors ≥ 3 left
open (`NoFiles`), and no client sockets left open (`NoneOpen`).
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.StaticFileServer
open Tcp Sys

abbrev WebSpec := tcp.sum sys
abbrev WebEv := TcpEv ⊕ SysEv

/-! ## Pure HTTP parsing, path validation, and response builders -/

/-- A safe single-segment filename: non-empty, no path separators, no NUL, not `.` or `..`. -/
def isSafeRel (name : String) : Bool :=
  !name.isEmpty && !name.contains '/' && !name.contains '\\' &&
    !name.contains '\x00' && name != "." && name != ".."

/-- Extract the raw target name after `GET /`, rejecting invalid UTF-8. -/
def extractGetTarget (raw : ByteArray) : Option String :=
  match String.fromUTF8? raw with
  | none => none
  | some text =>
    match text.splitOn "\r\n" with
    | line :: _ =>
      match line.splitOn " " with
      | "GET" :: target :: _ =>
        if target.startsWith "/" then some (target.drop 1).toString else none
      | _ => none
    | _ => none

/-- Parse `GET /<name> HTTP/...` and enforce `isSafeRel name`. -/
def parseGetFile (raw : ByteArray) : Option String :=
  match extractGetTarget raw with
  | some name => if isSafeRel name then some name else none
  | none => none

@[grind →] theorem isSafeRel_of_parseGetFile {raw : ByteArray} {name : String}
    (h : parseGetFile raw = some name) : isSafeRel name = true := by
  unfold parseGetFile at h
  cases h1 : extractGetTarget raw with
  | none => simp [h1] at h
  | some s =>
    rw [h1] at h
    by_cases hs : isSafeRel s = true
    · simp [hs] at h; subst h; exact hs
    · simp [hs] at h

def httpBytesResp (status : String) (body : ByteArray) : ByteArray :=
  s!"HTTP/1.1 {status}\r\nContent-Type: application/octet-stream\r\nContent-Length: {body.size}\r\nConnection: close\r\n\r\n".toUTF8 ++ body

def httpTextResp (status body : String) : ByteArray :=
  httpBytesResp status body.toUTF8

/-! ## Per-event security & resource-cleanup predicates -/

@[simp, grind =] def SafeOpen (root : String) (_ : List WebEv) : WebEv → Prop
  | .inr (.openF p _) => ∃ name, isSafeRel name = true ∧ p = root ++ "/" ++ name
  | .inr (.read _ _)  => True
  | .inr (.write _ _ _) => True
  | .inr (.close _ _) => True
  | .inl _            => True

def NoFiles (h : List WebEv) : Prop := ∀ fd, 3 ≤ fd → fdState (rights h) fd ≠ .open
def NoneOpen (h : List WebEv) : Prop := ∀ c, connState (lefts h) c ≠ .open
attribute [local grind] NoFiles NoneOpen

/-! ## Verified helpers and multi-interface server -/

method serveFile (root name : String) (c : Nat) (maxChunks : Nat := 1024)
    returns (r : Unit) in EffectfulProg WebSpec
  requires (h : List WebEv) =>
    isSafeRel name = true ∧ Every (SafeOpen root) h ∧ NoFiles h ∧
    connState (lefts h) c = .open ∧ ∀ c', c' ≠ c → connState (lefts h) c' ≠ .open
  signals False
  ensures safe : (fun h : List WebEv => Every (SafeOpen root) h)
  ensures fds  : (fun h : List WebEv => NoFiles h)
  ensures conn : (fun h : List WebEv => connState (lefts h) c = .open ∧ ∀ c', c' ≠ c → connState (lefts h) c' ≠ .open)
do
  match ← call (.inr (.openF (root ++ "/" ++ name))) with
  | .error _ =>
    let _ ← call (.inl (.send c (httpTextResp "404 Not Found" "not found\n")))
  | .ok fd =>
    let mut acc : ByteArray := .empty
    let mut rem : Nat := maxChunks
    let mut status : Nat := 0 -- 0 = reading, 1 = eof, 2 = error
    while status = 0 ∧ rem > 0
      invariant reading : (fun h : List WebEv =>
        Every (SafeOpen root) h ∧ fdState (rights h) fd = .open ∧
        (∀ fd', 3 ≤ fd' → fd' ≠ fd → fdState (rights h) fd' ≠ .open) ∧
        connState (lefts h) c = .open ∧ ∀ c', c' ≠ c → connState (lefts h) c' ≠ .open)
      decreasing remaining : rem
    do
      match ← call (.inr (.read fd)) with
      | .error _ => status := 2
      | .ok chunk =>
        if chunk.size = 0 then status := 1
        else acc := acc ++ chunk
      rem := rem - 1
    let _ ← call (.inr (.close fd))
    if status = 1 then
      let _ ← call (.inl (.send c (httpBytesResp "200 OK" acc)))
    else if status = 2 then
      let _ ← call (.inl (.send c (httpTextResp "500 Internal Server Error" "read error\n")))
    else
      let _ ← call (.inl (.send c (httpTextResp "413 Payload Too Large" "file too large\n")))

prove_correct serveFile by
  velvet_vcgen [serveFile] with finish (ematch := 10)

method handleClient (root : String) (c : Nat) returns (r : Unit) in EffectfulProg WebSpec
  requires (h : List WebEv) =>
    Every (SafeOpen root) h ∧ NoFiles h ∧
    connState (lefts h) c = .open ∧ ∀ c', c' ≠ c → connState (lefts h) c' ≠ .open
  signals False
  ensures safe  : (fun h : List WebEv => Every (SafeOpen root) h)
  ensures clean : (fun h : List WebEv => NoFiles h ∧ NoneOpen h)
do
  match ← call (.inl (.recv c)) with
  | .closed => call (.inl (.close c))
  | .failed => call (.inl (.close c))
  | .data raw =>
    match parseGetFile raw with
    | none =>
      let _ ← call (.inl (.send c (httpTextResp "400 Bad Request" "bad request\n")))
      call (.inl (.close c))
    | some name =>
      serveFile root name c
      call (.inl (.close c))

prove_correct handleClient by
  velvet_vcgen [handleClient] with finish (ematch := 10)

method staticFileServer (root : String) (fuel : Nat) returns (r : Unit) in EffectfulProg WebSpec
  requires (h : List WebEv) => h = []
  signals False
  ensures safe_paths : (fun h : List WebEv => Every (SafeOpen root) h)
  ensures no_leaks   : (fun h : List WebEv => NoFiles h ∧ NoneOpen h)
do
  let mut rem : Nat := fuel
  while rem > 0
    invariant idle : (fun h : List WebEv => Every (SafeOpen root) h ∧ NoFiles h ∧ NoneOpen h)
    decreasing remaining : rem
  do
    match ← call (.inl .accept) with
    | .error _ => pure ()
    | .ok c => handleClient root c
    rem := rem - 1

prove_correct staticFileServer by
  velvet_vcgen [staticFileServer] with finish (ematch := 10)

theorem staticFileServer_run_io (listener : Std.Internal.UV.TCP.Socket) (root : String) (fuel : Nat)
    (w : Void IO.RealWorld) :
    ∃ a gh s w',
      (run (Handler.sumIO (realTcp listener) realSys) (staticFileServer root fuel)).run
        (Ghost.mk [], (Handler.sumIO (realTcp listener) realSys).init) w = .ok (a, gh, s) w' ∧
      Every (SafeOpen root) gh.reveal ∧ NoFiles gh.reveal ∧ NoneOpen gh.reveal := by
  simpa [Named.mk_eq] using
    runIO_total (Handler.sumIO (realTcp listener) realSys) (staticFileServer.spec root fuel)
      (by simp [Named.mk_eq]) w

/-! ## Real executable multi-interface entrypoint -/

open Std.Internal.UV.TCP Std.Net in
def serveStatic (root : String) (port : UInt16) (fuel : Nat := 100000) : IO Unit := do
  let listener ← Socket.new
  listener.bind (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  listener.listen 16
  IO.eprintln s!"verified Velvet static file server ({root}, fuel={fuel}) listening on http://127.0.0.1:{port}"
  execIO (Handler.sumIO (realTcp listener) realSys) (staticFileServer root fuel)

end Velvet.Examples.IO.StaticFileServer
