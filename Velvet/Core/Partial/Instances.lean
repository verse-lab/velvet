module

import all Init.Internal.Order.Basic
public import Velvet.Core.Partial.Defs
public import Velvet.Core.ComputableBot

open Std.WP Lean.Order

universe u v w w'

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type w'} {divergencePre : EPred → Pred}

public instance : WPAdmissible Option.{u} (Pred := Prop) (EPred := Unit → Prop) (fun E => E ()) where
  wp_bot Q E := by rw [← LawfulComputableBot.bot_eq, Option.wp_apply_eq]; rfl
  admissible_wp P Q E hdiv := admissible_flatOrder (b := none) _ <| by
    change P ⊑ wp (none : Option _) Q E
    rwa [Option.wp_apply_eq]

public instance : WPAdmissible DivM.{u} (Pred := Prop) (EPred := Prop) (fun E => E) where
  wp_bot Q E := by rw [← LawfulComputableBot.bot_eq]; exact DivM.wp_div Q E
  admissible_wp P Q E hdiv := admissible_flatOrder (b := DivM.div) _ <| by
    change P ⊑ wp (DivM.div : DivM _) Q E
    rwa [DivM.wp_div]

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [∀ α, CCPO (m α)] [WPAdmissible m divergencePre] {ρ : Type u} :
    WPAdmissible (ReaderT ρ m) (Pred := ρ → Pred) (EPred := EPred) (fun E _ => divergencePre E) where
  wp_bot Q E := by
    ext r
    rw [ReaderT.wp_apply_eq]
    exact (congrArg (wp · _ E) (congrFun pi_bot_eq r)).trans (WPAdmissible.wp_bot (m := m) _ E)
  admissible_wp P Q E hdiv := by
    simp only [le_pi_eq_forall, ReaderT.wp_apply_eq]
    exact admissible_pi_apply _ fun r => WPAdmissible.admissible_wp (m := m) (P r) _ E (hdiv r)

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [∀ α, CCPO (m α)] [WPAdmissible m divergencePre] {σ : Type u} :
    WPAdmissible (StateT σ m) (Pred := σ → Pred) (EPred := EPred) (fun E _ => divergencePre E) where
  wp_bot Q E := by
    ext s
    rw [StateT.wp_apply_eq]
    exact (congrArg (wp · _ E) (congrFun pi_bot_eq s)).trans (WPAdmissible.wp_bot (m := m) _ E)
  admissible_wp P Q E hdiv := by
    simp only [le_pi_eq_forall, StateT.wp_apply_eq]
    exact admissible_pi_apply _ fun s => WPAdmissible.admissible_wp (m := m) (P s) _ E (hdiv s)

-- core's instance is stated over `PartialOrder` and is not found from a `CCPO`
public instance [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {ε : Type u} : MonoBind (ExceptT ε m) where
  bind_mono_left {α β} {x₁ x₂ : ExceptT ε m α} (f : α → ExceptT ε m β) (h : x₁ ⊑ x₂) := by
    change (ExceptT.bind x₁ f : m (Except ε β)) ⊑ (ExceptT.bind x₂ f : m (Except ε β))
    unfold ExceptT.bind
    apply MonoBind.bind_mono_left
    exact h
  bind_mono_right {α β} (x : ExceptT ε m α) {f₁ f₂ : α → ExceptT ε m β} (h : f₁ ⊑ f₂) := by
    change (ExceptT.bind x f₁ : m (Except ε β)) ⊑ (ExceptT.bind x f₂ : m (Except ε β))
    unfold ExceptT.bind
    apply MonoBind.bind_mono_right
    intro res
    cases res with
    | error e => exact PartialOrder.rel_refl
    | ok a => exact h a

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [∀ α, CCPO (m α)] [WPAdmissible m divergencePre] {ε : Type u} :
    WPAdmissible (ExceptT ε m) (Pred := Pred) (EPred := (ε → Pred) × EPred) (fun E => divergencePre E.2) where
  wp_bot Q E := by rw [ExceptT.wp_apply_eq]; exact WPAdmissible.wp_bot (m := m) _ _
  admissible_wp P Q E hdiv := by
    simp only [ExceptT.wp_apply_eq]
    exact WPAdmissible.admissible_wp (m := m) P _ E.2 hdiv

/-! Monads that cannot diverge, and stacks over them. -/

public instance : WPDivergence Id.{u} (Pred := Prop) (EPred := EStack⟨⟩) (fun _ => False) where
  mono _ h := h

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [WPDivergence m divergencePre] {ρ : Type u} :
    WPDivergence (ReaderT ρ m) (Pred := ρ → Pred) (EPred := EPred) (fun E _ => divergencePre E) where
  mono h _ := WPDivergence.mono (m := m) h

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [WPDivergence m divergencePre] {σ : Type u} :
    WPDivergence (StateT σ m) (Pred := σ → Pred) (EPred := EPred) (fun E _ => divergencePre E) where
  mono h _ := WPDivergence.mono (m := m) h

public instance [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [WPDivergence m divergencePre] {ε : Type u} :
    WPDivergence (ExceptT ε m) (Pred := Pred) (EPred := (ε → Pred) × EPred)
      (fun E => divergencePre E.2) where
  mono h := WPDivergence.mono (m := m) h.2
