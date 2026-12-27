import Velvet.Examples.IO.Sys

/-!
# Verified Unix `cat`

Copies `path` to stdout in chunks until EOF (or read/write error), closing `fd` on exit.

Verified guarantees:
- `cat_run_io`: in Lean's `IO` model, if `cat path` returns `.ok ()`, every non-empty chunk read
  from `path` was written to stdout in order (`output h = input h`), EOF was reached (`atEof h`),
  and no file descriptors ≥ 3 remain open (`NoFiles h`).
- `cat_always_faithful` & `cat_safe_fds`: on the program tree (including infinite files like
  `/dev/zero`), at every syscall `output h <+: input h` and only open fds are touched.
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.Cat
open Sys

/-! ## Trace projections (`input`, `output`, `atEof`) and per-event rule -/

@[simp, grind =] def inStep (l : List ByteArray) : SysEv → List ByteArray
  | .read _ (.ok b)    => if b.size = 0 then l else l ++ [b]
  | .read _ (.error _) => l
  | .openF _ _         => l
  | .write _ _ _       => l
  | .close _ _         => l

@[simp, grind =] def outStep (l : List ByteArray) : SysEv → List ByteArray
  | .write 1 b (.ok _) => l ++ [b]
  | .write _ _ _       => l
  | .read _ _          => l
  | .openF _ _         => l
  | .close _ _         => l

@[simp, grind =] def eofStep (b : Bool) : SysEv → Bool
  | .read _ (.ok d)    => d.size = 0
  | .read _ (.error _) => b
  | .openF _ _         => b
  | .write _ _ _       => b
  | .close _ _         => b

def input (h : List SysEv) : List ByteArray := h.foldl inStep []
def output (h : List SysEv) : List ByteArray := h.foldl outStep []
def atEof (h : List SysEv) : Bool := h.foldl eofStep false

@[simp, grind =] theorem input_nil : input [] = [] := rfl
@[simp, grind =] theorem output_nil : output [] = [] := rfl
@[simp, grind =] theorem atEof_nil : atEof [] = false := rfl
@[simp, grind =] theorem input_append (h e) : input (h ++ [e]) = inStep (input h) e := by simp [input, List.foldl_append]
@[simp, grind =] theorem output_append (h e) : output (h ++ [e]) = outStep (output h) e := by simp [output, List.foldl_append]
@[simp, grind =] theorem atEof_append (h e) : atEof (h ++ [e]) = eofStep (atEof h) e := by simp [atEof, List.foldl_append]

/-- Every syscall of `cat path` only opens `path`, reads/closes the opened `fd`, and writes stdout. -/
@[simp, grind =] def CatStep (path : String) (h : List SysEv) : SysEv → Prop
  | .openF p _   => p = path ∧ h = []
  | .read fd _   => .openF path (.ok fd) ∈ h
  | .write fd _ _ => fd = 1
  | .close fd _  => .openF path (.ok fd) ∈ h

/-- Every chunk written to stdout so far is a prefix of the chunks read from the file so far. -/
def Faithful (h : List SysEv) : Prop := output h <+: input h
def NoFiles (h : List SysEv) : Prop := ∀ fd, 3 ≤ fd → fdState h fd ≠ .open
attribute [local grind] NoFiles

@[grind ←] theorem faithful_of_eq {h} (e : output h = input h) : Faithful h := by simp [Faithful, e]
@[grind .] theorem faithful_read (h fd r) (e : output h = input h) : Faithful (h ++ [.read fd r]) := by
  cases r <;> simp [Faithful, e]; split <;> simp
@[grind =] theorem faithful_close (h fd r) : Faithful (h ++ [.close fd r]) = Faithful h := by simp [Faithful]
@[grind =] theorem faithful_werr (h fd b e) : Faithful (h ++ [.write fd b (.error e)]) = Faithful h := by simp [Faithful, outStep]
@[grind .] theorem faithful_write (h fd b r) (e : input h = output h ++ [b]) : Faithful (h ++ [.write fd b r]) := by
  simp only [Faithful, output_append, input_append, e, inStep]; unfold outStep; split <;> simp_all

abbrev CatInv (path : String) (h : List SysEv) : Prop := Faithful h ∧ Every (CatStep path) h

/-! ## Verified `cat` -/

set_option velvet.semantics.termination "partial" in
method cat (path : String) returns (r : Except String Unit) in Maintaining (CatInv path) sys
  requires (h : List SysEv) => h = []
  signals True
  ensures copied : (fun h : List SysEv => r = .ok () → output h = input h ∧ atEof h)
  ensures closed : (fun h : List SysEv => NoFiles h)
do
  match ← call (.openF path) with
  | .error e => return .error e
  | .ok fd =>
    let mut res : Except String Unit := .ok ()
    let mut go := true
    while go
      invariant copying : (fun h : List SysEv =>
        fdState h fd = .open ∧ fdState h 1 = .open ∧
        (∀ fd', 3 ≤ fd' → fd' ≠ fd → fdState h fd' ≠ .open) ∧
        .openF path (.ok fd) ∈ h ∧ CatInv path h ∧
        ((go = true ∨ res = .ok ()) → output h = input h) ∧
        (go = false ∧ res = .ok () → atEof h))
    do
      match ← call (.read fd) with
      | .error e => res := .error e; go := false
      | .ok b =>
        if b.size = 0 then go := false
        else match ← call (.write 1 b) with
          | .error e => res := .error e; go := false
          | .ok () => pure ()
    let _ ← call (.close fd)
    return res

prove_correct cat by
  velvet_vcgen [cat] with finish

/-! ## Guarantees for both finite AND infinite runs -/

theorem cat_always (path : String) : Always (CatInv path) (Except String Unit) (cat path) [] :=
  Always.of_triple (cat.spec path) [] (by simp [Named.mk_eq])

theorem cat_always_faithful (path : String) {y h'}
    (hr : Reaches (cat path) [] y h') : Faithful h' ∧ Every (CatStep path) h' :=
  (cat_always path).inv_of_reaches ⟨by simp [Faithful], by simp⟩ hr

theorem cat_safe_fds (path : String) {β : Type} {o : SysOp β} {k h'}
    (hr : Reaches (cat path) [] (.vis (.call o) k) h') : sys.pre h' o :=
  (cat_always path).pre_of_reaches hr

theorem cat_run_io (path : String) (w : Void IO.RealWorld) :
    match (run realSys (cat path)).run (Ghost.mk [], realSys.init) w with
    | .ok (r, gh, _) _ => (r = .ok () → output gh.reveal = input gh.reveal ∧ atEof gh.reveal) ∧ NoFiles gh.reveal
    | .error e _ => e = Classical.ofNonempty := by
  have := runIO_sound realSys (cat.spec path) (by simp [Named.mk_eq]) w
  revert this
  generalize (run realSys (cat path)).run (Ghost.mk [], realSys.init) w = res
  intro this
  cases res with
  | error e _ => simpa [realSys, Named.mk_eq] using this
  | ok p _ => simpa [Named.mk_eq] using this

/-! ## Executable `cat` runner on the real OS filesystem -/

def mainCat (path : String) : IO UInt32 := do
  match ← execIO realSys (cat path) with
  | .ok () => pure 0
  | .error msg => IO.eprintln s!"cat: {path}: {msg}"; pure 1

end Velvet.Examples.IO.Cat
