import Velvet
import Velvet.Core.FreerMonad.IO
import Std.Internal.UV.TCP

/-!
# Generic TCP Server Interface (`tcp`) and Real `IO` Handler (`realTcp`)

Completely application-agnostic: knows ONLY about connection lifecycle (`unused` → `open` → `closed`).
Echo servers, HTTP servers, or any custom TCP protocol can all share this exact `tcp` interface
and `realTcp` handler without modifying either one.
-/

open Std.WP Effectful

namespace Velvet.Examples.IO.Tcp

inductive ConnSt where
  | unused | open | closed
deriving DecidableEq

inductive RecvRes where
  | data (b : ByteArray)
  | closed
  | failed

inductive TcpOp : Type → Type where
  | accept : TcpOp (Except String Nat)
  | recv (c : Nat) : TcpOp RecvRes
  | send (c : Nat) (b : ByteArray) : TcpOp Bool
  | close (c : Nat) : TcpOp Unit

inductive TcpEv where
  | accept (r : Except String Nat)
  | recv (c : Nat) (r : RecvRes)
  | send (c : Nat) (b : ByteArray) (ok : Bool)
  | close (c : Nat)

@[simp, grind =] def connStep (st : ConnSt) (c : Nat) : TcpEv → ConnSt
  | .accept (.ok c')  => if c = c' then .open else st
  | .accept (.error _) => st
  | .recv _ _         => st
  | .send _ _ _       => st
  | .close c'         => if c = c' then .closed else st

def connState (h : List TcpEv) (c : Nat) : ConnSt :=
  h.foldl (fun st e => connStep st c e) .unused

@[simp, grind =] theorem connState_nil (c : Nat) : connState [] c = .unused := rfl

@[simp, grind =] theorem connState_append (h : List TcpEv) (e : TcpEv) (c : Nat) :
    connState (h ++ [e]) c = connStep (connState h c) c e := by
  simp [connState, List.foldl_append]

def tcp : EffectSpec TcpOp TcpEv where
  log
    | .accept, r    => .accept r
    | .recv c, r    => .recv c r
    | .send c b, ok => .send c b ok
    | .close c, ()  => .close c
  pre h
    | .accept   => True
    | .recv c   => connState h c = .open
    | .send c _ => connState h c = .open
    | .close c  => connState h c = .open
  post h
    | .accept, .ok c => connState h c = .unused
    | _, _           => True

@[simp, grind =] theorem tcp_log_accept (r) : tcp.log .accept r = .accept r := rfl
@[simp, grind =] theorem tcp_log_recv (c r) : tcp.log (.recv c) r = .recv c r := rfl
@[simp, grind =] theorem tcp_log_send (c b ok) : tcp.log (.send c b) ok = .send c b ok := rfl
@[simp, grind =] theorem tcp_log_close (c) : tcp.log (.close c) () = .close c := rfl
@[simp, grind =] theorem tcp_pre_accept (h) : tcp.pre h .accept = True := rfl
@[simp, grind =] theorem tcp_pre_recv (h c) : tcp.pre h (.recv c) = (connState h c = .open) := rfl
@[simp, grind =] theorem tcp_pre_send (h c b) : tcp.pre h (.send c b) = (connState h c = .open) := rfl
@[simp, grind =] theorem tcp_pre_close (h c) : tcp.pre h (.close c) = (connState h c = .open) := rfl
@[simp, grind =] theorem tcp_post_accept_ok (h c) : tcp.post h .accept (.ok c) = (connState h c = .unused) := rfl
@[simp, grind =] theorem tcp_post_accept_err (h e) : tcp.post h .accept (.error e) = True := rfl
@[simp, grind =] theorem tcp_post_recv (h c r) : tcp.post h (.recv c) r = True := rfl
@[simp, grind =] theorem tcp_post_send (h c b ok) : tcp.post h (.send c b) ok = True := rfl
@[simp, grind =] theorem tcp_post_close (h c) : tcp.post h (.close c) () = True := rfl

/-! ## Real Lean `IO` handler over `Std.Internal.UV.TCP` -/

open Std.Internal.UV.TCP in
def await {α : Type} (p : IO (IO.Promise (Except IO.Error α))) : IO α := do
  match ← IO.wait (← p).result? with
  | some (.ok a) => pure a
  | some (.error e) => throw e
  | none => throw (IO.userError "socket operation dropped")

open Std.Internal.UV.TCP in
structure TcpState where
  next  : Nat
  conns : List (Nat × Socket)

open Std.Internal.UV.TCP in
def realTcp (listener : Socket) : IOHandler tcp where
  State := TcpState
  init := ⟨0, []⟩
  Inv s h := ∀ c, s.next ≤ c → connState h c = .unused
  inv_init _ _ := rfl
  exec s
    | .accept => attempt (await listener.accept) >>= fun
        | .ok sock => pure (.ok s.next, ⟨s.next + 1, (s.next, sock) :: s.conns⟩)
        | .error e => pure (.error e, s)
    | .recv c =>
        match s.conns.lookup c with
        | none => pure (.failed, s)
        | some sock =>
          attempt (await (sock.recv? 65536)) >>= fun
            | .ok (some b) => pure (.data b, s)
            | .ok none     => pure (.closed, s)
            | .error _     => pure (.failed, s)
    | .send c b =>
        match s.conns.lookup c with
        | none => pure (false, s)
        | some sock =>
          attempt (await (sock.send #[b])) >>= fun
            | .ok _    => pure (true, s)
            | .error _ => pure (false, s)
    | .close c =>
        match s.conns.lookup c with
        | none => pure ((), s)
        | some sock =>
          attempt (await sock.shutdown) >>= fun _ =>
            pure ((), ⟨s.next, s.conns.filter (·.1 ≠ c)⟩)
  epost := (fun _ => False, False)
  exec_ok s h o hinv hpre := by
    cases o with
    | accept =>
      refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun r => ?_)
      cases r with
      | ok sock =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨hinv _ (Nat.le_refl _), fun c (hc : s.next + 1 ≤ c) => ?_⟩
        simp [show c ≠ s.next by omega, hinv c (by omega)]
      | error e =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c hc => ?_⟩
        simp [hinv c hc]
    | recv c =>
      dsimp only
      cases s.conns.lookup c with
      | none =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩
        simp [hinv c' hc]
      | some sock =>
        refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun r => ?_)
        cases r with
        | ok mb =>
          cases mb <;> (refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩; simp [hinv c' hc])
        | error e =>
          refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩
          simp [hinv c' hc]
    | send c b =>
      dsimp only
      cases s.conns.lookup c with
      | none =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩
        simp [hinv c' hc]
      | some sock =>
        refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun r => ?_)
        cases r <;> (refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩; simp [hinv c' hc])
    | close c =>
      dsimp only
      have hne : ∀ c', s.next ≤ c' → c' ≠ c := fun c' hc heq => by
        subst heq; have := hinv c' hc; simp_all
      cases s.conns.lookup c with
      | none =>
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' hc => ?_⟩
        simp [hne c' hc, hinv c' hc]
      | some sock =>
        refine WPMonad.bind_le_wp_bind (m := IO) _ _ _ _ (attempt_wp fun _ => ?_)
        refine WPMonad.pure_le_wp_pure (m := IO) _ _ _ ⟨trivial, fun c' (hc : s.next ≤ c') => ?_⟩
        simp [hne c' hc, hinv c' hc]

end Velvet.Examples.IO.Tcp
