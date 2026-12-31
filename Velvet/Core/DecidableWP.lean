module

public import Std.WP
public import Velvet.Core.DivM

@[expose] public section

namespace Velvet.Testing

/-- The result of checking one supplied input against a method contract. -/
inductive TestVerdict where
  | pass
  | fail
  | discard
  deriving Repr, BEq, DecidableEq

class DecidableAssertion (Pred : Type u) where
  PointwiseDecidable : Pred → Type u

abbrev PointwiseDecidable {Pred : Type u} [DecidableAssertion Pred] (p : Pred) :=
  DecidableAssertion.PointwiseDecidable p

instance : DecidableAssertion Prop where
  PointwiseDecidable p := Decidable p

instance {α : Type u} {Pred : Type v} [DecidableAssertion Pred] :
    DecidableAssertion (α → Pred) where
  PointwiseDecidable p := ∀ a, PointwiseDecidable (p a)

instance [DecidableAssertion P] [DecidableAssertion Q] : DecidableAssertion (P × Q) where
  PointwiseDecidable p := PointwiseDecidable p.1 × PointwiseDecidable p.2

/-- The end of an exception postcondition stack `EStack⟨…⟩`, whose layers are products. -/
instance : DecidableAssertion Std.WP.EStackEnd where
  PointwiseDecidable _ := Unit

open Std.WP Lean.Order

/-- Given that `post` and `epost` are decidable assertions (`postDec`, `epostDec`), the weakest
precondition `wp x post epost` is a decidable assertion too. -/
class DecidableWP (m : Type u → Type v) (Pred : outParam (Type w))
    (EPred : outParam (Type z)) [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] [DecidableAssertion Pred] [DecidableAssertion EPred] where
  decideWP {α : Type u} (x : m α) (post : α → Pred) (epost : EPred)
    (postDec : ∀ a, PointwiseDecidable (post a)) (epostDec : PointwiseDecidable epost) :
    PointwiseDecidable (wp x post epost)

abbrev decideWP {m : Type u → Type v} [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] [DecidableAssertion Pred] [DecidableAssertion EPred]
    [DecidableWP m Pred EPred] {α : Type u} (x : m α) (post : α → Pred) (epost : EPred)
    (postDec : ∀ a, PointwiseDecidable (post a)) (epostDec : PointwiseDecidable epost) :=
  DecidableWP.decideWP x post epost postDec epostDec

instance : DecidableWP Id Prop EStack⟨⟩ where
  decideWP x post epost postDec _ := by rw [Id.wp_apply_eq]; exact postDec x

instance : DecidableWP Option Prop (Unit → Prop) where
  decideWP x post epost postDec epostDec := by
    rw [Option.wp_apply_eq]
    exact match x with
    | some a => postDec a
    | none => epostDec ()

instance : DecidableWP DivM Prop Prop where
  decideWP x post epost postDec epostDec := by
    rw [DivM.wp_apply_eq]
    exact match x with
    | .ret a => postDec a
    | .div => epostDec

instance : DecidableWP (Except ε) Prop (ε → Prop) where
  decideWP x post epost postDec epostDec := by
    rw [Except.wp_apply_eq]
    exact match x with
    | .ok a => postDec a
    | .error e => epostDec e

instance {m : Type u → Type v} {S : Type u}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [DecidableAssertion Pred] [DecidableAssertion EPred] [DecidableWP m Pred EPred] :
    DecidableWP (StateT S m) (S → Pred) EPred where
  decideWP x post epost postDec epostDec := fun s => by
    rw [StateT.wp_apply_eq]
    exact decideWP (x.run s) (fun (a, s') => post a s') epost
      (fun (a, s') => postDec a s') epostDec

instance {m : Type u → Type v} {R : Type u}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [DecidableAssertion Pred] [DecidableAssertion EPred] [DecidableWP m Pred EPred] :
    DecidableWP (ReaderT R m) (R → Pred) EPred where
  decideWP x post epost postDec epostDec := fun r => by
    rw [ReaderT.wp_apply_eq]
    exact decideWP (x.run r) (fun a => post a r) epost (fun a => postDec a r) epostDec

instance {m : Type u → Type v} {ε : Type u}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [DecidableAssertion Pred] [DecidableAssertion EPred] [DecidableWP m Pred EPred] :
    DecidableWP (ExceptT ε m) Pred ((ε → Pred) × EPred) where
  decideWP x post epost postDec epostDec := by
    rw [ExceptT.wp_apply_eq]
    exact decideWP x.run (pushExcept post epost.fst) epost.snd
      (fun r => match r with
        | .ok a => postDec a
        | .error e => epostDec.1 e) epostDec.2

instance {m : Type u → Type v} {Pred : Type u}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [DecidableAssertion Pred] [DecidableAssertion EPred] [DecidableWP m Pred EPred] :
    DecidableWP (OptionT m) Pred ((Unit → Pred) × EPred) where
  decideWP x post epost postDec epostDec := by
    rw [OptionT.wp_apply_eq]
    exact decideWP x.run (pushOption post epost.fst) epost.snd
      (fun r => match r with
        | some a => postDec a
        | none => epostDec.1 ()) epostDec.2

instance : DecidableWP (EStateM ε S) (S → Prop) (ε → S → Prop) where
  decideWP x post epost postDec epostDec := fun s => by
    rw [EStateM.wp_apply_eq]
    exact show Decidable (match x s with
      | .ok a s' => post a s'
      | .error e s' => epost e s') from
    match x s with
    | .ok a s' => postDec a s'
    | .error e s' => epostDec e s'

/-- Keep execution behind a thunk so rejected inputs never run the program. -/
def check (pre : Prop) (preDec : Decidable pre) (run : Unit → Bool) : TestVerdict :=
  match preDec with
  | .isFalse _ => .discard
  | .isTrue _ => if run () then .pass else .fail

end Velvet.Testing
