module

public import Std.WP
public import Velvet.Core.WPMonadExact
public import Init.Internal.Order.MonadTail

open Std.WP Lean.Order

@[expose] public section

universe u v

/-- A monad whose only effect is divergence: `.div` diverges, `.ret a` returns `a`. Its `wp` sends
`.div` to the divergence postcondition: `False` for total correctness, `True` for partial. -/
inductive DivM (α : Type u) : Type u where
  | div : DivM α
  | ret (a : α) : DivM α
  deriving DecidableEq, Repr

namespace DivM

section Monad

def bind {α : Type u} {β : Type v} : DivM α → (α → DivM β) → DivM β
  | .div, _ => .div
  | .ret a, f => f a

instance : Monad DivM where
  pure := DivM.ret
  bind := DivM.bind

@[simp] theorem pure_eq {α : Type u} (a : α) : (Pure.pure a : DivM α) = .ret a := rfl
@[simp] theorem bind_div {α β : Type u} (f : α → DivM β) :
    ((.div : DivM α) >>= f) = (.div : DivM β) := rfl
@[simp] theorem bind_ret {α β : Type u} (a : α) (f : α → DivM β) :
    ((.ret a : DivM α) >>= f) = f a := rfl

instance : LawfulMonad DivM := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

instance {α : Type u} : PartialOrder (DivM α) :=
  inferInstanceAs (PartialOrder (FlatOrder (DivM.div : DivM α)))

instance {α : Type u} : CCPO (DivM α) :=
  inferInstanceAs (CCPO (FlatOrder (DivM.div : DivM α)))

instance : MonoBind DivM where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {α β x f₁ f₂} h := by
    cases x
    · exact FlatOrder.rel.refl
    · exact h _

instance : MonadTail DivM where
  instCCPO _ := inferInstance
  bind_mono_right h := MonoBind.bind_mono_right h

end Monad

section WP

instance wpInst {α : Type u} : WP (DivM α) α Prop Prop where
  trans x := PredTrans.mk
    (fun post epost => match x with | .div => epost | .ret a => post a)
    (fun hpost hepost => by cases x with | div => exact hepost | ret a => exact hpost a)

theorem wp_apply_eq {α : Type u} (x : DivM α) (post : α → Prop) (epost : Prop) :
    wp x post epost = match x with | .div => epost | .ret a => post a := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

@[simp] theorem wp_div {α : Type u} (post : α → Prop) (epost : Prop) :
    wp (DivM.div : DivM α) post epost = epost := wp_apply_eq .div post epost

@[simp] theorem wp_ret {α : Type u} (a : α) (post : α → Prop) (epost : Prop) :
    wp (DivM.ret a) post epost = post a := wp_apply_eq (.ret a) post epost

instance instWPMonad : WPMonad DivM.{u} Prop Prop where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  bind_le_wp_bind x _ _ _ := by
    cases x <;>
      simp only [WP.wp, WP.trans, PredTrans.apply_mk, bind_div, bind_ret] <;>
      exact PartialOrder.rel_refl

instance instWPMonadExact : WPMonadExact DivM.{u} Prop Prop where
  wp_pure_le_pure _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  wp_bind_le_bind x _ _ _ := by
    cases x <;>
      simp only [WP.wp, WP.trans, PredTrans.apply_mk, bind_div, bind_ret] <;>
      exact PartialOrder.rel_refl

end WP

end DivM
