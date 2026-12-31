module

public import Std.WP

open Std.WP Lean.Order

@[expose] public section

/-- A `WPMonad` whose `pure` and `bind` inequalities are equations: it also supplies the reverse
inequalities, so `wp` of `pure` and of `>>=` can be rewritten exactly. -/
class WPMonadExact (m : Type u → Type v) (Pred : outParam (Type w)) (EPosts : outParam (Type w'))
    [Monad m] [Assertion Pred] [Assertion EPosts] extends WPMonad m Pred EPosts where
  wp_pure_le_pure (x : α) (post : α → Pred) (eposts : EPosts) :
    (toWP α).wp (pure (f := m) x) post eposts ⊑ post x
  wp_bind_le_bind (x : m α) (f : α → m β) (post : β → Pred) (eposts : EPosts) :
    (toWP β).wp (x >>= f) post eposts ⊑ (toWP α).wp x (fun a => (toWP β).wp (f a) post eposts) eposts

namespace WPMonadExact

variable {m : Type u → Type v} {Pred : Type w} {EPosts : Type w'}
  [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonadExact m Pred EPosts]

theorem wp_pure (x : α) (post : α → Pred) (eposts : EPosts) :
    (WPMonad.toWP α).wp (pure (f := m) x) post eposts = post x :=
  PartialOrder.rel_antisymm (WPMonadExact.wp_pure_le_pure x post eposts) (WPMonad.pure_le_wp_pure x post eposts)

theorem wp_bind (x : m α) (f : α → m β) (post : β → Pred) (eposts : EPosts) :
    (WPMonad.toWP β).wp (x >>= f) post eposts
      = (WPMonad.toWP α).wp x (fun a => (WPMonad.toWP β).wp (f a) post eposts) eposts :=
  PartialOrder.rel_antisymm (WPMonadExact.wp_bind_le_bind x f post eposts) (WPMonad.bind_le_wp_bind x f post eposts)

end WPMonadExact

section Instances

instance Id.instWPMonadExact : WPMonadExact Id.{u} Prop EStack⟨⟩ where
  wp_pure_le_pure _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  wp_bind_le_bind _ _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl

instance Option.instWPMonadExact : WPMonadExact Option.{u} Prop (Unit → Prop) where
  wp_pure_le_pure _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  wp_bind_le_bind x _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    cases x <;> exact id

instance Except.instWPMonadExact {ε : Type u} : WPMonadExact (Except ε) Prop (ε → Prop) where
  wp_pure_le_pure _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  wp_bind_le_bind x _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    cases x <;> exact id

instance EStateM.instWPMonadExact {ε σ : Type} :
    WPMonadExact (EStateM ε σ) (σ → Prop) (ε → σ → Prop) where
  wp_pure_le_pure _ _ _ _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact PartialOrder.rel_refl
  wp_bind_le_bind x _ _ _ s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk, bind, EStateM.bind]
    cases x s <;> exact id

instance StateT.instWPMonadExact {σ : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type z}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonadExact m Pred EPosts] :
    WPMonadExact (StateT σ m) (σ → Pred) EPosts where
  wp_pure_le_pure x post eposts s := by
    rw [StateT.wp_apply_eq]
    exact WPMonadExact.wp_pure_le_pure (m := m) (x, s) (fun p => post p.1 p.2) eposts
  wp_bind_le_bind x f post eposts s := by
    simp only [StateT.wp_apply_eq]
    exact WPMonadExact.wp_bind_le_bind (m := m) (x.run s) (fun p => (f p.1).run p.2)
      (fun p => post p.1 p.2) eposts

instance ReaderT.instWPMonadExact {ρ : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type z}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonadExact m Pred EPosts] :
    WPMonadExact (ReaderT ρ m) (ρ → Pred) EPosts where
  wp_pure_le_pure x post eposts r := by
    rw [ReaderT.wp_apply_eq]
    exact WPMonadExact.wp_pure_le_pure (m := m) x (fun a => post a r) eposts
  wp_bind_le_bind x f post eposts r := by
    simp only [ReaderT.wp_apply_eq]
    exact WPMonadExact.wp_bind_le_bind (m := m) (x.run r) (fun a => (f a).run r)
      (fun a => post a r) eposts

instance ExceptT.instWPMonadExact {ε : Type u} {m : Type u → Type v} {Pred : Type w} {EPosts : Type z}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonadExact m Pred EPosts] :
    WPMonadExact (ExceptT ε m) Pred ((ε → Pred) × EPosts) where
  wp_pure_le_pure x post eposts := by
    rw [ExceptT.wp_apply_eq]
    exact WPMonadExact.wp_pure_le_pure (m := m) (Except.ok x) (pushExcept post eposts.fst) eposts.snd
  wp_bind_le_bind x f post eposts := by
    simp only [ExceptT.wp_apply_eq]
    refine PartialOrder.rel_trans
      (WPMonadExact.wp_bind_le_bind (m := m) x.run _ (pushExcept post eposts.fst) eposts.snd) ?_
    apply WP.wp_monotone_post
    intro r
    cases r with
    | ok a =>
      simp only [pushExcept]
      exact PartialOrder.rel_refl
    | error e =>
      simp only [pushExcept]
      exact WPMonadExact.wp_pure_le_pure (m := m) (Except.error e) (pushExcept post eposts.fst) eposts.snd

instance OptionT.instWPMonadExact {m : Type u → Type v} {Pred : Type u} {EPosts : Type z}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonadExact m Pred EPosts] :
    WPMonadExact (OptionT m) Pred ((Unit → Pred) × EPosts) where
  wp_pure_le_pure x post eposts := by
    rw [OptionT.wp_apply_eq]
    exact WPMonadExact.wp_pure_le_pure (m := m) (some x) (pushOption post eposts.fst) eposts.snd
  wp_bind_le_bind x f post eposts := by
    simp only [OptionT.wp_apply_eq]
    refine PartialOrder.rel_trans
      (WPMonadExact.wp_bind_le_bind (m := m) x.run _ (pushOption post eposts.fst) eposts.snd) ?_
    apply WP.wp_monotone_post
    intro r
    cases r with
    | some a =>
      simp only [pushOption]
      exact PartialOrder.rel_refl
    | none =>
      simp only [pushOption]
      exact WPMonadExact.wp_pure_le_pure (m := m) none (pushOption post eposts.fst) eposts.snd

end Instances

