import Velvet
import Velvet.Core.FreerMonad.IO

/-!
# Unix File Descriptor Interface (`sys`) and Real `IO` Handler

One minimal `EffectSpec` for Unix-style file descriptors:
- `openF path` returns a fresh unused fd (or an error message)
- `read fd`, `write fd b`, `close fd` require `fd` to be open
- fds 0, 1, 2 (stdin, stdout, stderr) start open.

Notice: no `Protocol` state machine, no `Channel`/`Kind`/`Provide`/`Distinguish` classes,
and just two `fdState` lemmas instead of 45 lines of boilerplate.
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.Sys

inductive FdSt where
  | unused | open | closed
deriving DecidableEq

inductive SysOp : Type → Type where
  | openF (path : String) : SysOp (Except String Nat)
  | read  (fd : Nat) : SysOp (Except String ByteArray)
  | write (fd : Nat) (b : ByteArray) : SysOp (Except String Unit)
  | close (fd : Nat) : SysOp (Except String Unit)

inductive SysEv where
  | openF (path : String) (r : Except String Nat)
  | read  (fd : Nat) (r : Except String ByteArray)
  | write (fd : Nat) (b : ByteArray) (r : Except String Unit)
  | close (fd : Nat) (r : Except String Unit)

@[simp, grind =] def fdStep (st : FdSt) (fd : Nat) : SysEv → FdSt
  | .openF _ (.ok fd')  => if fd = fd' then .open else st
  | .openF _ (.error _) => st
  | .read _ _           => st
  | .write _ _ _        => st
  | .close fd' _        => if fd = fd' then .closed else st

def fdState (h : List SysEv) (fd : Nat) : FdSt :=
  h.foldl (fun st e => fdStep st fd e) (if fd < 3 then .open else .unused)

@[simp, grind =] theorem fdState_nil (fd : Nat) :
    fdState [] fd = if fd < 3 then .open else .unused := rfl

@[simp, grind =] theorem fdState_append (h : List SysEv) (e : SysEv) (fd : Nat) :
    fdState (h ++ [e]) fd = fdStep (fdState h fd) fd e := by
  simp [fdState, List.foldl_append]

def sys : EffectSpec SysOp SysEv where
  log
    | .openF p, r    => .openF p r
    | .read fd, r    => .read fd r
    | .write fd b, r => .write fd b r
    | .close fd, r   => .close fd r
  pre h
    | .openF _    => True
    | .read fd    => fdState h fd = .open
    | .write fd _ => fdState h fd = .open
    | .close fd   => fdState h fd = .open
  post h
    | .openF _, .ok fd => fdState h fd = .unused
    | _, _             => True

@[simp, grind =] theorem sys_log_openF (p r) : sys.log (.openF p) r = .openF p r := rfl
@[simp, grind =] theorem sys_log_read (fd r) : sys.log (.read fd) r = .read fd r := rfl
@[simp, grind =] theorem sys_log_write (fd b r) : sys.log (.write fd b) r = .write fd b r := rfl
@[simp, grind =] theorem sys_log_close (fd r) : sys.log (.close fd) r = .close fd r := rfl
@[simp, grind =] theorem sys_pre_openF (h p) : sys.pre h (.openF p) = True := rfl
@[simp, grind =] theorem sys_pre_read (h fd) : sys.pre h (.read fd) = (fdState h fd = .open) := rfl
@[simp, grind =] theorem sys_pre_write (h fd b) : sys.pre h (.write fd b) = (fdState h fd = .open) := rfl
@[simp, grind =] theorem sys_pre_close (h fd) : sys.pre h (.close fd) = (fdState h fd = .open) := rfl
@[simp, grind =] theorem sys_post_openF_ok (h p fd) : sys.post h (.openF p) (.ok fd) = (fdState h fd = .unused) := rfl
@[simp, grind =] theorem sys_post_openF_err (h p e) : sys.post h (.openF p) (.error e) = True := rfl
@[simp, grind =] theorem sys_post_read (h fd r) : sys.post h (.read fd) r = True := rfl
@[simp, grind =] theorem sys_post_write (h fd b r) : sys.post h (.write fd b) r = True := rfl
@[simp, grind =] theorem sys_post_close (h fd r) : sys.post h (.close fd) r = True := rfl

/-! ## Real Lean `IO` handler -/

structure OS where
  next  : Nat
  table : List (Nat × IO.FS.Stream)

def OS.stream (s : OS) (fd : Nat) : IO IO.FS.Stream :=
  match fd with
  | 0 => IO.getStdin
  | 1 => IO.getStdout
  | 2 => IO.getStderr
  | fd => match s.table.lookup fd with
    | some st => pure st
    | none => throw (IO.userError s!"bad file descriptor {fd}")

def realSys : IOHandler sys where
  State := OS
  init := ⟨3, []⟩
  Inv s h := 3 ≤ s.next ∧ ∀ fd, s.next ≤ fd → fdState h fd = .unused
  inv_init := ⟨Nat.le_refl _, fun fd (h : 3 ≤ fd) => by simp; omega⟩
  exec s
    | .openF p => attempt (IO.FS.Handle.mk p .read) >>= fun
        | .ok hdl => pure (.ok s.next, ⟨s.next + 1, (s.next, .ofHandle hdl) :: s.table⟩)
        | .error e => pure (.error e, s)
    | .read fd => attempt (s.stream fd >>= fun st => st.read 65536) >>= fun r => pure (r, s)
    | .write fd b => attempt (s.stream fd >>= fun st => st.write b *> st.flush) >>= fun r => pure (r, s)
    | .close fd => pure (.ok (), ⟨s.next, s.table.filter (·.1 ≠ fd)⟩)
  epost := (fun _ => False, False)
  exec_ok s h o hinv hpre := by
    obtain ⟨h3, hfree⟩ := hinv
    cases o with
    | openF p =>
      refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun r => ?_)
      cases r with
      | ok hdl =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _
          ⟨hfree _ (Nat.le_refl _), Nat.le_succ_of_le h3, fun fd (hfd : s.next + 1 ≤ fd) => ?_⟩
        simp [show fd ≠ s.next by omega, hfree fd (by omega)]
      | error e =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, h3, fun fd hfd => ?_⟩
        simp [hfree fd hfd]
    | read fd =>
      refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun _ => ?_)
      refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, h3, fun fd' hfd => ?_⟩
      simp [hfree fd' hfd]
    | write fd b =>
      refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun _ => ?_)
      refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, h3, fun fd' hfd => ?_⟩
      simp [hfree fd' hfd]
    | close fd =>
      refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, h3, fun fd' hfd => ?_⟩
      have hne : fd' ≠ fd := fun h => by subst h; have := hfree fd' hfd; simp_all
      simp [hne, hfree fd' hfd]

end Velvet.Examples.IO.Sys
