module

public import Velvet.Core.Loop.Gadgets
public import Velvet.Core.Loop.Classes
public import Velvet.Core.Specs
public import Velvet.Core.Partial
public import Std.WP.Gadget.ForIn
public import Std.WP.Triple.SpecLemmas
public import Std.Internal.ForIn

/-!
# Loop specifications

The specifications `velvet_vcgen` applies to Velvet's loop gadgets (`Gadgets.lean`) and to Lean's
own `for` loops.

A loop's `.done` exits (`break`, `return`, and a `while` condition turning false) either go
straight to the code after the loop, or, with `done_with`, establish the `done_with` condition,
which the code after the loop then starts from. A `return` always goes straight to the code after
the loop, which returns the value.

## How the specs are written

- A spec without `done_with` ends in a postcondition `Q` that `vcgen` fills in with what the code
  after the loop needs, as for `Spec.pure`. Its exits go to `Q`, so the code after the loop is
  verified once per exit.
- Each kind of loop has one core rule over `forIn` (`LoopPartial.partial_inv`,
  `whileLoopTotal_core`, `Spec.forIn'_list_state_inv`, `Spec.forIn'_list_inv_done`). Each `@[spec]`
  theorem instantiates one for its gadget: it picks where exits go (`Q`, `done`, or `onExit Q
  done`) and, for a body that can `return`, the invariant `noReturn inv`.
- What one iteration establishes is written with the reducible definitions below (`ForInStep.elim`,
  `decreasingPost`, `noReturn`, `onExit`), not with inline `match`es: each inline `match`
  compiles to its own matcher, and `vcgen` cannot unify the matchers of different theorems. Sym
  unfolds reducible definitions when it loads a spec, and `vcgen` reduces the `match` once the
  body's `ForInStep` is known, so the VCs state `inv i'` or `Q i` directly.
- Each `@[spec]` theorem's docstring names its gadget, whose docstring shows the loop it comes
  from.
- Facts about the cursor are wrapped in `Named.mk` (`h_mem`, `h_prefix`, `h_last`, `h_empty`,
  `h_nonempty`), so they become hypotheses with those names.

## Naming variables with `binderNameHint`

`binderNameHint v binder e` is `e`. When `vcgen` introduces the variable `v`, it names it after
`binder`'s first lambda, or after the names of the pattern its `match` uses, as long as that name
is one the user wrote (not `__pref` or a macro-generated name). Without a hint, the variable
appears in the VCs as `b✝`. Every premise that introduces a variable the user sees gets one:

- the loop state, after the invariant: `binderNameHint b inv <| inv b` names `b` after
  `fun i => …`, or a tuple state after `fun (i, s) => …`;
- the current element, after the body: `binderNameHint cur f` names it after `fun x h_mem s => …`;
- the state at an exit: `binderNameHint s done (done s)`;
- the visited and remaining elements, which have no lambda in the user's code: the binder is
  written for the purpose, as in `fun rest : List α => (rest, `rest)`. The name also appears in
  the body: terms are shared up to binder names, which would merge the hints for `pref` and
  `rest`, and a body like `f rest` would be eta-reduced away from its binder.
-/
open Std.Internal
open Std.WP
open Std.WP.Assertion
open Lean.Order

universe u u₁ u₂ v w uμ

namespace Loop

open Gadget

/-! ## What one iteration establishes -/

section Post
variable {β : Type u} {Pred : Type u₁} [Assertion Pred]

/-- `ForInStep.elim` that also decreases the measure: `.yield i'` gives
`⌜⟪termination : WellFoundedRelation.rel (n - i') (n - i)⟫⌝ ⊓ inv i'`. -/
@[expose, reducible] public noncomputable def decreasingPost (inv : β → Pred)
    {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ) (exit : β → Pred) (b : β) :
    ForInStep β → Pred :=
  ForInStep.elim exit (fun b' => match measure b, measure b' with
    | ⟨name, stx, current⟩, ⟨_, _, next⟩ =>
      ⌜Named.mk name stx (WellFoundedRelation.rel next current)⌝ ⊓ inv b')

/-- A `Nat` measure decreases along `<`. -/
@[vcgen_simp] public theorem wfRel_nat (a b : Nat) : WellFoundedRelation.rel a b = (a < b) :=
  rfl

/-- A pair measure decreases lexicographically. -/
@[vcgen_simp] public theorem wfRel_prod {α : Type u} {α' : Type u₁}
    [WellFoundedRelation α] [WellFoundedRelation α'] (a b : α) (a' b' : α') :
    WellFoundedRelation.rel (a, a') (b, b') =
      (WellFoundedRelation.rel a b ∨ a = b ∧ WellFoundedRelation.rel a' b') :=
  propext Prod.lex_def

/-- `noReturn inv (none, s)` is `inv s`, and `noReturn inv (some r, s)` is `⊥`. -/
@[expose, reducible] public noncomputable def noReturn {γ τ : Type u} (inv : τ → Pred) :
    Option γ × τ → Pred
  | (none, s) => inv s
  | (some _, _) => ⊥

/-- `onExit Q done (some r, s)` is `Q (some r, s)`, and `onExit Q done (none, s)` is `done s`. -/
@[expose, reducible] public def onExit {γ τ : Type u} (Q : Option γ × τ → Pred) (done : τ → Pred) :
    Option γ × τ → Pred
  | (some r, s) => Q (some r, s)
  | (none, s) => done s

end Post

/-! ## Postconditions -/

/-- Weaken a triple's postcondition. -/
public theorem triple_post_le {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {α : Type u} {x : m α} {P : Pred} {Q Q' : α → Pred} {epost : EPred}
    (h : Triple x P Q epost) (hQ : ∀ a, Q a ⊑ Q' a) : Triple x P Q' epost :=
  ⟨PartialOrder.rel_trans h.le_wp (WP.wp_monotone_post hQ)⟩

/-- A loop that ends in `onExit Q done` ends in `Q`, once `done` leads to `Q`. -/
public theorem triple_onExit {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {γ τ : Type u} {x : m (Option γ × τ)} {P : Pred} {Q : Option γ × τ → Pred} {done : τ → Pred}
    {epost : EPred}
    (h : Triple x P (onExit Q done) epost) (hD : ∀ s, binderNameHint s done (done s) ⊑ Q (none, s)) :
    Triple x P Q epost :=
  triple_post_le h fun b => by
    rcases b with ⟨_ | r, s⟩
    · exact hD s
    · exact PartialOrder.rel_refl

/-- A loop step proved for every state whose return slot is empty covers every state, since
`noReturn` holds of no other. -/
public theorem noReturn_step {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {γ τ α : Type u} {inv : τ → Pred} {x : Option γ × τ → m α}
    {post : Option γ × τ → α → Pred} {epost : EPred}
    (h : ∀ s, Triple (x (none, s)) (inv s) (post (none, s)) epost) :
    ∀ b, Triple (x b) (noReturn inv b) (post b) epost
  | (none, s) => h s
  | (some _, _) => ⟨bot_le _⟩

/-- `noReturn inv` entails what every state with an empty return slot entails. -/
public theorem noReturn_le {Pred : Type u₁} [Assertion Pred] {γ τ : Type u}
    {inv : τ → Pred} {X : Pred} (h : ∀ s, inv s ⊑ X) :
    ∀ b : Option γ × τ, noReturn inv b ⊑ X
  | (none, s) => h s
  | (some _, _) => bot_le _

/-- `noReturn inv` entails `Q` wherever every state with an empty return slot does. -/
public theorem noReturn_le_fun {Pred : Type u₁} [Assertion Pred] {γ τ : Type u}
    {inv : τ → Pred} {Q : Option γ × τ → Pred} (h : ∀ s, inv s ⊑ Q (none, s)) :
    ∀ b, noReturn inv b ⊑ Q b
  | (none, s) => h s
  | (some _, _) => bot_le _

/-- Weaken a triple's precondition. -/
public theorem triple_pre_le {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {α : Type u} {x : m α} {P P' : Pred} {Q : α → Pred} {epost : EPred}
    (hP : P' ⊑ P) (h : Triple x P Q epost) : Triple x P' Q epost :=
  ⟨PartialOrder.rel_trans hP h.le_wp⟩

/-- An implication from a true proposition gives its conclusion. -/
public theorem himp_of_true_le {Pred : Type u₁} [Assertion Pred]
    [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)] {p : Prop} (hp : p) (X : Pred) :
    (⌜p⌝ ⇨ X) ⊑ X := by
  have h_meet : (⌜p⌝ ⊓ (⌜p⌝ ⇨ X)) ⊑ X := meet_himp_le
  have h_top : (⌜p⌝ : Pred) = ⊤ := by simp [hp]
  rw [h_top] at h_meet ⊢
  rw [top_meet] at h_meet
  exact h_meet

/-- Total-correctness rule for a `while` loop: every iteration re-establishes `inv` and decreases
`measure`, and every exit establishes `exit`. -/
public theorem whileLoopTotal_core
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m Lean.Loop Unit] [LoopFold m Lean.Loop]
    {β : Type u} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred}
    (inv exit : β → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure exit b) einv) :
    Triple (forIn Lean.Loop.mk init f) (inv init) exit einv :=
  ⟨LoopFold.total_inv inv exit (InvImage WellFoundedRelation.rel fun b => (measure b).value)
      (InvImage.wf _ WellFoundedRelation.wf) fun b =>
    PartialOrder.rel_trans (step b).le_wp <| WP.wp_monotone_post fun r => by
      cases r with
      | done b' => exact PartialOrder.rel_refl
      | yield b' =>
        show decreasingPost inv measure exit b (.yield b') ⊑ _
        cases hb : measure b with
        | mk name stx current =>
          cases hb' : measure b' with
          | mk name' stx' next =>
            simp only [decreasingPost, ForInStep.elim, InvImage, hb, hb', Named.mk_eq]
            exact le_meet _ _ _ (meet_le_right _ _) (meet_le_left _ _)⟩

/-- The spec for `Gadget.whileLoopPartial` without `done_with`: every exit goes straight to the code
after the loop. -/
@[spec 1200]
public theorem Spec.whileLoopPartial
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂} {divergencePre : EPred → Pred}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m PartialLoop Unit] [LoopPartial m PartialLoop divergencePre]
    {β : Type u} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred} {Q : β → Pred}
    (inv : β → Pred)
    (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, Triple (f () b) (binderNameHint b inv <| inv b) (ForInStep.elim Q inv) einv) :
    Triple (Gadget.whileLoopPartial init f inv none) (inv init) Q einv :=
  ⟨LoopPartial.partial_inv inv Q hdiv fun b => (step b).le_wp⟩

/-- The spec for `Gadget.whileLoopPartial` with `done_with`: every exit establishes `done`, which the
code after the loop starts from. -/
@[spec 1200]
public theorem Spec.whileLoopPartialAndDone
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂} {divergencePre : EPred → Pred}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m PartialLoop Unit] [LoopPartial m PartialLoop divergencePre]
    {β : Type u} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred}
    (inv done : β → Pred)
    (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, Triple (f () b) (binderNameHint b inv <| inv b) (ForInStep.elim done inv) einv) :
    Triple (Gadget.whileLoopPartial init f inv (some done)) (inv init)
      (fun b => binderNameHint b done <| done b) einv :=
  ⟨LoopPartial.partial_inv inv done hdiv fun b => (step b).le_wp⟩

/-- The spec for `Gadget.whileLoopPartialReturning` with `done_with`: a `return` goes straight to the
code after the loop, and every other exit establishes `done`. -/
@[spec 1200]
public theorem Spec.whileLoopPartialAndDoneReturning
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂} {divergencePre : EPred → Pred}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m PartialLoop Unit] [LoopPartial m PartialLoop divergencePre]
    {γ τ : Type u} {init : Option γ × τ} {f : Unit → Option γ × τ → m (ForInStep (Option γ × τ))}
    {einv : EPred} {Q : Option γ × τ → Pred}
    (inv done : τ → Pred)
    (hdiv : ∀ s, inv s ⊑ divergencePre einv)
    (step : ∀ s, Triple (f () (none, s)) (binderNameHint s inv <| inv s)
      (ForInStep.elim (onExit Q done) (noReturn inv)) einv)
    (hD : ∀ s, binderNameHint s done (done s) ⊑ Q (none, s)) :
    Triple (Gadget.whileLoopPartialReturning init f inv (some done)) (noReturn inv init) Q einv :=
  triple_onExit ⟨LoopPartial.partial_inv (noReturn inv) _ (noReturn_le hdiv) fun b =>
    (noReturn_step (inv := inv) (x := f ()) (post := fun _ => ForInStep.elim (onExit Q done) (noReturn inv))
      step b).le_wp⟩ hD

/-- The spec for `Gadget.whileLoopPartialReturning` without `done_with`: every exit goes straight to
the code after the loop. -/
@[spec 1200]
public theorem Spec.whileLoopPartialReturning
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂} {divergencePre : EPred → Pred}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m PartialLoop Unit] [LoopPartial m PartialLoop divergencePre]
    {γ τ : Type u} {init : Option γ × τ} {f : Unit → Option γ × τ → m (ForInStep (Option γ × τ))}
    {einv : EPred} {Q : Option γ × τ → Pred}
    (inv : τ → Pred)
    (hdiv : ∀ s, inv s ⊑ divergencePre einv)
    (step : ∀ s, Triple (f () (none, s)) (binderNameHint s inv <| inv s)
      (ForInStep.elim Q (noReturn inv)) einv) :
    Triple (Gadget.whileLoopPartialReturning init f inv none) (noReturn inv init) Q einv :=
  ⟨LoopPartial.partial_inv (noReturn inv) Q (noReturn_le hdiv) fun b =>
    (noReturn_step (inv := inv) (x := f ()) (post := fun _ => ForInStep.elim Q (noReturn inv)) step b).le_wp⟩

/-- The spec for `Gadget.whileLoopTotal` without `done_with`: every exit goes straight to the code
after the loop. -/
@[spec 1200]
public theorem Spec.whileLoopTotal
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m Lean.Loop Unit] [LoopFold m Lean.Loop]
    {β : Type u} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred} {Q : β → Pred}
    (inv : β → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure Q b) einv) :
    Triple (Gadget.whileLoopTotal init f inv none (Ghost.mk measure)) (inv init) Q einv :=
  whileLoopTotal_core inv Q measure step

/-- The spec for `Gadget.whileLoopTotal` with `done_with`: every exit establishes `done`, which the
code after the loop starts from. -/
@[spec 1200]
public theorem Spec.whileLoopTotalAndDone
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m Lean.Loop Unit] [LoopFold m Lean.Loop]
    {β : Type u} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred}
    (inv done : β → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure done b) einv) :
    Triple (Gadget.whileLoopTotal init f inv (some done) (Ghost.mk measure)) (inv init)
      (fun b => binderNameHint b done <| done b) einv :=
  whileLoopTotal_core inv done measure step

/-- The spec for `Gadget.whileLoopTotalReturning` with `done_with`: a `return` goes straight to the
code after the loop, and every other exit establishes `done`. -/
@[spec 1200]
public theorem Spec.whileLoopTotalAndDoneReturning
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m Lean.Loop Unit] [LoopFold m Lean.Loop]
    {γ τ : Type u} {init : Option γ × τ} {f : Unit → Option γ × τ → m (ForInStep (Option γ × τ))}
    {einv : EPred} {Q : Option γ × τ → Pred}
    (inv done : τ → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : τ → Named.Measure μ)
    (step : ∀ s,
      Triple (f () (none, s)) (binderNameHint s inv <| inv s)
        (decreasingPost (noReturn inv) (fun b => measure b.2) (onExit Q done) (none, s)) einv)
    (hD : ∀ s, binderNameHint s done (done s) ⊑ Q (none, s)) :
    Triple (Gadget.whileLoopTotalReturning init f inv (some done) (Ghost.mk measure)) (noReturn inv init) Q einv :=
  triple_onExit (whileLoopTotal_core (noReturn inv) _ (fun b => measure b.2)
    (noReturn_step (inv := inv) (x := f ())
      (post := fun b => decreasingPost (noReturn inv) (fun b => measure b.2) (onExit Q done) b) step)) hD

/-- The spec for `Gadget.whileLoopTotalReturning` without `done_with`: every exit goes straight to
the code after the loop. -/
@[spec 1200]
public theorem Spec.whileLoopTotalReturning
    {m : Type u → Type v} {Pred : Type u₁} {EPred : Type u₂}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [ForIn m Lean.Loop Unit] [LoopFold m Lean.Loop]
    {γ τ : Type u} {init : Option γ × τ} {f : Unit → Option γ × τ → m (ForInStep (Option γ × τ))}
    {einv : EPred} {Q : Option γ × τ → Pred}
    (inv : τ → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : τ → Named.Measure μ)
    (step : ∀ s,
      Triple (f () (none, s)) (binderNameHint s inv <| inv s)
        (decreasingPost (noReturn inv) (fun b => measure b.2) Q (none, s)) einv) :
    Triple (Gadget.whileLoopTotalReturning init f inv none (Ghost.mk measure)) (noReturn inv init) Q einv :=
  whileLoopTotal_core (noReturn inv) Q (fun b => measure b.2)
    (noReturn_step (inv := inv) (x := f ())
      (post := fun b => decreasingPost (noReturn inv) (fun b => measure b.2) Q b) step)

/-! ## `for` loops with a state invariant -/

/-- A `for` loop over a list whose invariant only mentions the loop state: every exit goes
straight to `exit`, and so does running out of elements, from `inv`. -/
public theorem Spec.forIn'_list_state_inv
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {xs : List α} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv exit : β → Pred)
    {epost : EPred}
    (step : ∀ cur (h : cur ∈ xs) b,
      Triple (f cur h b) (binderNameHint cur f <| binderNameHint b inv <| inv b)
        (ForInStep.elim exit inv) epost)
    (hEnd : ∀ b, inv b ⊑ exit b) :
    Triple (forIn' xs init f) (inv init) exit epost := by
  let inv' : Invariant α β Pred := fun _ suff b =>
    match suff with
    | [] => exit b
    | _ :: _ => inv b
  have h := Spec.forIn'_list (init := init) inv' fun pref cur suff h b =>
    triple_post_le (step cur (by simp [h]) b) fun r => by
      cases r with
      | yield b' =>
        cases suff with
        | nil => exact hEnd b'
        | cons => exact PartialOrder.rel_refl
      | done b' => exact PartialOrder.rel_refl
  cases xs with
  | nil => exact ⟨PartialOrder.rel_trans (hEnd init) h.le_wp⟩
  | cons => exact h

set_option linter.unusedVariables false in
/-- The spec for `Gadget.forLoopWithInvariant`: every exit goes straight to the code after the loop,
and so does running out of elements, from the invariant. -/
@[spec]
public theorem Spec.forLoopWithInvariant
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} {d : Membership α ρ} [ForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureForIn' m ρ α]
    {xs : ρ} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)} {Q : β → Pred}
    (inv : β → Pred)
    {epost : EPred}
    (step : ∀ cur (h : Named.mk `h_mem none (cur ∈ ForIn.toList xs)) b,
      Triple (f cur ((LawfulMemForInId.mem_toList_iff).mp h) b)
        (binderNameHint cur f <| binderNameHint b inv <| inv b)
        (ForInStep.elim Q inv) epost)
    (hEnd : ∀ b, binderNameHint b inv (inv b) ⊑ Q b) :
    Triple (forLoopWithInvariant xs init f inv) (inv init) Q epost := by
  unfold Gadget.forLoopWithInvariant
  rw [PureForIn'.forIn'_eq]
  exact Spec.forIn'_list_state_inv (init := init) inv Q step hEnd

/-- The spec for `Gadget.forLoopWithInvariantReturning`: every exit goes straight to the code after
the loop, and so does running out of elements, from the invariant. -/
@[spec]
public theorem Spec.forLoopWithInvariantReturning
    {α : Type u₁} {γ τ : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} {d : Membership α ρ} [ForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureForIn' m ρ α]
    {xs : ρ} {init : Option γ × τ} {f : (a : α) → a ∈ xs → Option γ × τ → m (ForInStep (Option γ × τ))}
    {Q : Option γ × τ → Pred}
    (inv : τ → Pred)
    {epost : EPred}
    (step : ∀ cur (h : Named.mk `h_mem none (cur ∈ ForIn.toList xs)) s,
      Triple (f cur ((LawfulMemForInId.mem_toList_iff).mp h) (none, s))
        (binderNameHint cur f <| binderNameHint s inv <| inv s)
        (ForInStep.elim Q (noReturn inv)) epost)
    (hEnd : ∀ s, binderNameHint s inv (inv s) ⊑ Q (none, s)) :
    Triple (forLoopWithInvariantReturning xs init f inv) (noReturn inv init) Q epost := by
  have h := Spec.forLoopWithInvariant (xs := xs) (init := init) (f := f) (noReturn inv)
    (fun cur hc => noReturn_step (inv := inv) (x := fun b => f cur ((LawfulMemForInId.mem_toList_iff).mp hc) b)
      (post := fun _ => ForInStep.elim Q (noReturn inv)) (step cur hc))
    (noReturn_le_fun hEnd)
  unfold Gadget.forLoopWithInvariant at h
  unfold Gadget.forLoopWithInvariantReturning
  exact h

/-- Lean's own `for` loop, which carries no invariant: every exit, and finishing the last element,
goes straight to the code after the loop, as does an empty collection. -/
@[spec high]
public theorem Spec.forInTop
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} [ForIn m ρ α] [ForIn Id ρ α] [PureForIn m ρ α]
    {xs : ρ} {init : β} {f : α → β → m (ForInStep β)} {Q : β → Pred}
    {epost : EPred}
    (step : ∀ pref cur suff (_h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ cur :: suff)) b,
      Triple (f cur b) (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <|
          binderNameHint suff (fun rest : List α => (rest, `rest)) ⊤) (ForInStep.elim Q (fun b' => ⌜Named.mk `h_last none (suff = [])⌝ ⇨ Q b')) epost) :
    Triple (forIn xs init f) (⌜Named.mk `h_empty none (ForIn.toList xs = [])⌝ ⇨ Q init) Q epost := by
  rw [PureForIn.forIn_eq]
  let inv : Invariant α β Pred := fun _ suff b =>
    match suff with
    | [] => Q b
    | _ :: _ => ⊤
  have h := Spec.forIn_list (init := init) inv fun pref cur suff h b =>
    triple_post_le (step pref cur suff h b) fun r => by
      cases r with
      | yield b' =>
        cases suff with
        | nil => exact himp_of_true_le rfl _
        | cons => exact le_top _
      | done b' => exact PartialOrder.rel_refl
  refine triple_pre_le ?_ h
  cases ForIn.toList xs with
  | nil => exact himp_of_true_le rfl _
  | cons => exact le_top _

/-- `Spec.forInTop` for Lean's own `for h : x in xs` loop. -/
@[spec high]
public theorem Spec.forIn'Top
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} {d : Membership α ρ} [ForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureForIn' m ρ α]
    {xs : ρ} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)} {Q : β → Pred}
    {epost : EPred}
    (step : ∀ pref cur suff (h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ cur :: suff)) b,
      Triple (f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at h; simp [h])) b) (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <|
          binderNameHint suff (fun rest : List α => (rest, `rest)) ⊤)
        (ForInStep.elim Q (fun b' => ⌜Named.mk `h_last none (suff = [])⌝ ⇨ Q b')) epost) :
    Triple (forIn' xs init f) (⌜Named.mk `h_empty none (ForIn.toList xs = [])⌝ ⇨ Q init) Q epost := by
  rw [PureForIn'.forIn'_eq]
  let inv : Invariant α β Pred := fun _ suff b =>
    match suff with
    | [] => Q b
    | _ :: _ => ⊤
  have h := Spec.forIn'_list (init := init)
    (f := fun a h b => f a ((LawfulMemForInId.mem_toList_iff).mp h) b) inv
    fun pref cur suff h b =>
      triple_post_le (step pref cur suff h b) fun r => by
        cases r with
        | yield b' =>
          cases suff with
          | nil => exact himp_of_true_le rfl _
          | cons => exact le_top _
        | done b' => exact PartialOrder.rel_refl
  refine triple_pre_le ?_ h
  cases ForIn.toList xs with
  | nil => exact himp_of_true_le rfl _
  | cons => exact le_top _

/-! ## `for` loops with `done_with` -/

public theorem Spec.forIn_init_le
    {α : Type u₁} {β : Type (max u₁ u₂)}
    {Pred : Type (max u₁ u₂)} [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    (xs : List α) (init : β)
    (inv : List α → α → List α → β → Pred)
    (done : List α → β → Pred) :
    ((⌜xs = []⌝ ⇨ done [] init) ⊓ (⨅ cur, ⨅ rest, ⌜xs = cur :: rest⌝ ⇨ inv [] cur rest init)) ⊑
      (match xs with | [] => done [] init | cur :: rest => inv [] cur rest init) := by
  cases xs with
  | nil =>
    have h1 := meet_le_left (⌜([] : List α) = []⌝ ⇨ done [] init)
      (⨅ (cur : α), ⨅ (rest : List α), ⌜([] : List α) = cur :: rest⌝ ⇨ inv [] cur rest init)
    have h2 : (⌜([] : List α) = []⌝ ⇨ done [] init) ⊑ done [] init := by
      have h_meet : (⌜([] : List α) = []⌝ ⊓ (⌜([] : List α) = []⌝ ⇨ done [] init)) ⊑ done [] init := meet_himp_le
      have h_top : ⌜([] : List α) = []⌝ = (⊤ : Pred) := by simp
      rw [h_top]
      rw [h_top, top_meet] at h_meet
      exact h_meet
    exact PartialOrder.rel_trans h1 h2
  | cons head tail =>
    have h1 := meet_le_right (⌜head :: tail = []⌝ ⇨ done [] init)
      (⨅ (cur : α), ⨅ (rest : List α), ⌜head :: tail = cur :: rest⌝ ⇨ inv [] cur rest init)
    have h2 := iInf_le (i := head) (fun cur => ⨅ (rest : List α), ⌜head :: tail = cur :: rest⌝ ⇨ inv [] cur rest init)
    have h3 := iInf_le (i := tail) (fun rest => ⌜head :: tail = head :: rest⌝ ⇨ inv [] head rest init)
    have h4 : (⌜head :: tail = head :: tail⌝ ⇨ inv [] head tail init) ⊑ inv [] head tail init := by
      have h_meet : (⌜head :: tail = head :: tail⌝ ⊓ (⌜head :: tail = head :: tail⌝ ⇨ inv [] head tail init)) ⊑ inv [] head tail init := meet_himp_le
      have h_top : ⌜head :: tail = head :: tail⌝ = (⊤ : Pred) := by simp
      rw [h_top]
      rw [h_top, top_meet] at h_meet
      exact h_meet
    exact PartialOrder.rel_trans (PartialOrder.rel_trans (PartialOrder.rel_trans h1 h2) h3) h4


/-- A `for` loop over a list with a cursor-dependent invariant and an exit condition `done`: every
exit establishes `done`, and so does finishing the last element. -/
public theorem Spec.forIn'_list_inv_done
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    [Assertion EPred] [WPMonad m Pred EPred]
    {xs : List α} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv : List α → α → List α → β → Pred)
    (done : List α → β → Pred)
    {epost : EPred}
    (step_mid : ∀ pref cur next rest (h : xs = pref ++ cur :: next :: rest) b,
      Triple
        (f cur (by simp [h]) b)
        (binderNameHint pref inv <| binderNameHint cur f <| binderNameHint b (inv pref cur (next :: rest)) <|
          inv pref cur (next :: rest) b)
        (ForInStep.elim (done xs) (inv (pref ++ [cur]) next rest))
        epost)
    (step_last : ∀ pref cur (h : xs = pref ++ [cur]) b,
      Triple
        (f cur (by simp [h]) b)
        (binderNameHint pref inv <| binderNameHint cur f <| binderNameHint b (inv pref cur []) <|
          inv pref cur [] b)
        (ForInStep.elim (done xs) (done xs))
        epost) :
    Triple
      (forIn' xs init f)
      ((⌜xs = []⌝ ⇨ done [] init) ⊓ (⨅ cur, ⨅ rest, ⌜xs = cur :: rest⌝ ⇨ inv [] cur rest init))
      (fun b => binderNameHint b (done xs) <| done xs b)
      epost := by
  let inv' : Invariant α β Pred := fun pref suff b =>
    match suff with
    | [] => done xs b
    | cur :: rest => inv pref cur rest b
  have step : ∀ pref cur suff (h : xs = pref ++ cur :: suff) b,
      Triple
        (f cur (by simp [h]) b)
        (inv' pref (cur :: suff) b)
        (fun r => match r with
          | .yield b' => inv' (pref ++ [cur]) suff b'
          | .done b' => inv' xs [] b')
        epost := by
    intro pref cur suff h b
    cases suff with
    | cons next rest =>
      exact triple_post_le (step_mid pref cur next rest h b) fun r => by
        cases r <;> exact PartialOrder.rel_refl
    | nil =>
      exact triple_post_le (step_last pref cur h b) fun r => by
        cases r <;> exact PartialOrder.rel_refl
  have h := Spec.forIn'_list (init := init) inv' step
  apply Triple.intro
  exact PartialOrder.rel_trans (Spec.forIn_init_le xs init inv done) (by cases xs <;> exact h.le_wp)

/-- The spec for `Gadget.forLoopWithInvariantAndDone`: every exit establishes `done`, which the code
after the loop starts from. -/
@[spec]
public theorem Spec.forLoopWithInvariantAndDone
    {α : Type u₁} {β : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} {d : Membership α ρ} [ForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureForIn' m ρ α]
    {xs : ρ} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv : List α → α → List α → β → Pred)
    (done : List α → β → Pred)
    {epost : EPred}
    (step_mid : ∀ pref cur next rest (h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ cur :: next :: rest)) b,
      Triple
        (f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at h; simp [h])) b)
        (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <|
          binderNameHint next (fun next : α => (next, `next)) <| binderNameHint rest (fun rest : List α => (rest, `rest)) <|
          binderNameHint b (inv pref cur (next :: rest)) <|
          inv pref cur (next :: rest) b)
        (ForInStep.elim (done (ForIn.toList xs)) (inv (pref ++ [cur]) next rest))
        epost)
    (step_last : ∀ pref cur (h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ [cur])) b,
      Triple
        (f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at h; simp [h])) b)
        (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <| binderNameHint b (inv pref cur []) <|
          inv pref cur [] b)
        (ForInStep.elim (done (ForIn.toList xs)) (done (ForIn.toList xs)))
        epost) :
    Triple
      (forLoopWithInvariantAndDone xs init f inv done)
      ((⌜Named.mk `h_empty none (ForIn.toList xs = [])⌝ ⇨ done [] init) ⊓ (⨅ cur, ⨅ rest, binderNameHint cur f <| binderNameHint rest (fun rest : List α => (rest, `rest)) <|
          ⌜Named.mk `h_nonempty none (ForIn.toList xs = cur :: rest)⌝ ⇨ inv [] cur rest init))
      (fun b => binderNameHint b (done (ForIn.toList xs)) <| done (ForIn.toList xs) b)
      epost := by
  unfold Gadget.forLoopWithInvariantAndDone
  rw [PureForIn'.forIn'_eq]
  exact Spec.forIn'_list_inv_done (xs := ForIn.toList xs) (init := init) (f := fun a h b => f a ((LawfulMemForInId.mem_toList_iff).mp h) b) inv done step_mid step_last

/-- The spec for `Gadget.forLoopWithInvariantAndDoneReturning`: a `return` goes straight to the code
after the loop, and every other exit establishes `done`. -/
@[spec]
public theorem Spec.forLoopWithInvariantAndDoneReturning
    {α : Type u₁} {γ τ : Type (max u₁ u₂)} {m : Type (max u₁ u₂) → Type v}
    {Pred : Type (max u₁ u₂)} {EPred : Type (max u₁ u₂)}
    [Monad m] [Assertion Pred] [∀ P : Pred, Lean.Order.PreservesSup (Lean.Order.meet P)]
    [Assertion EPred] [WPMonad m Pred EPred]
    {ρ : Type w} {d : Membership α ρ} [ForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureForIn' m ρ α]
    {xs : ρ} {init : Option γ × τ} {f : (a : α) → a ∈ xs → Option γ × τ → m (ForInStep (Option γ × τ))}
    {Q : Option γ × τ → Pred}
    (inv : List α → α → List α → τ → Pred)
    (done : List α → τ → Pred)
    {epost : EPred}
    (step_mid : ∀ pref cur next rest (h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ cur :: next :: rest)) s,
      Triple
        (f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at h; simp [h])) (none, s))
        (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <|
          binderNameHint next (fun next : α => (next, `next)) <| binderNameHint rest (fun rest : List α => (rest, `rest)) <|
          binderNameHint s (inv pref cur (next :: rest)) <|
          inv pref cur (next :: rest) s)
        (ForInStep.elim (onExit Q (done (ForIn.toList xs))) (noReturn (inv (pref ++ [cur]) next rest)))
        epost)
    (step_last : ∀ pref cur (h : Named.mk `h_prefix none (ForIn.toList xs = pref ++ [cur])) s,
      Triple
        (f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at h; simp [h])) (none, s))
        (binderNameHint pref (fun pref : List α => (pref, `pref)) <| binderNameHint cur f <| binderNameHint s (inv pref cur []) <|
          inv pref cur [] s)
        (ForInStep.elim (onExit Q (done (ForIn.toList xs))) (onExit Q (done (ForIn.toList xs))))
        epost)
    (hD : ∀ s, binderNameHint s (done (ForIn.toList xs)) (done (ForIn.toList xs) s) ⊑ Q (none, s)) :
    Triple
      (forLoopWithInvariantAndDoneReturning xs init f inv done)
      ((⌜Named.mk `h_empty none (ForIn.toList xs = [])⌝ ⇨ onExit Q (done []) init) ⊓
        (⨅ cur, ⨅ rest, binderNameHint cur f <| binderNameHint rest (fun rest : List α => (rest, `rest)) <|
          ⌜Named.mk `h_nonempty none (ForIn.toList xs = cur :: rest)⌝ ⇨ noReturn (inv [] cur rest) init))
      Q epost := by
  have h := Spec.forLoopWithInvariantAndDone (xs := xs) (init := init) (f := f)
    (fun pref cur rest => noReturn (inv pref cur rest)) (fun l => onExit Q (done l))
    (fun pref cur next rest hh => noReturn_step (inv := inv pref cur (next :: rest))
      (x := fun b => f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at hh; simp [hh])) b)
      (post := fun _ => ForInStep.elim (onExit Q (done (ForIn.toList xs)))
        (noReturn (inv (pref ++ [cur]) next rest)))
      (step_mid pref cur next rest hh))
    (fun pref cur hh => noReturn_step (inv := inv pref cur [])
      (x := fun b => f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [Named.mk_eq] at hh; simp [hh])) b)
      (post := fun _ => ForInStep.elim (onExit Q (done (ForIn.toList xs))) (onExit Q (done (ForIn.toList xs))))
      (step_last pref cur hh))
  unfold Gadget.forLoopWithInvariantAndDone at h
  unfold Gadget.forLoopWithInvariantAndDoneReturning
  exact triple_onExit (done := done (ForIn.toList xs)) h hD

/-! ## Lemmas for range loops -/

@[simp, grind =]
public theorem list_append_cons_ne_nil {α} (l1 : List α) (x : α) (l2 : List α) :
    (l1 ++ x :: l2 = []) ↔ False := by simp

@[grind →]
public theorem list_range_head {n : Nat} {cur : Nat} {rest : List Nat} (h : List.range n = cur :: rest) :
    cur = 0 := by
  have : (List.range n)[0]? = (cur :: rest)[0]? := by rw [h]
  simp only [List.getElem?_cons_zero] at this
  cases n with
  | zero => simp at h
  | succ m =>
    rw [List.getElem?_range] at this
    · cases this; rfl
    · omega

@[grind →]
public theorem list_range_mem {n : Nat} {pref : List Nat} {cur : Nat} {rest : List Nat}
    (h : List.range n = pref ++ cur :: rest) : cur = pref.length ∧ cur < n := by
  have hcur : (List.range n)[pref.length]? = (pref ++ cur :: rest)[pref.length]? := by rw [h]
  rw [List.getElem?_append_right (by omega)] at hcur
  simp only [Nat.sub_self, List.getElem?_cons_zero] at hcur
  have hlen_lt : pref.length < n := by
    have := congrArg List.length h
    simp only [List.length_range, List.length_append, List.length_cons] at this
    omega
  rw [List.getElem?_range hlen_lt] at hcur
  cases hcur
  omega

@[grind →]
public theorem list_range_next {n : Nat} {pref : List Nat} {cur next : Nat} {rest : List Nat}
    (h : List.range n = pref ++ cur :: next :: rest) : next = cur + 1 ∧ cur + 1 ≤ n := by
  have hcur : (List.range n)[pref.length]? = (pref ++ cur :: next :: rest)[pref.length]? := by rw [h]
  have hnext : (List.range n)[pref.length + 1]? = (pref ++ cur :: next :: rest)[pref.length + 1]? := by rw [h]
  rw [List.getElem?_append_right (by omega)] at hcur
  simp only [Nat.sub_self, List.getElem?_cons_zero] at hcur
  have hlen : pref.length + 1 - pref.length = 1 := by omega
  rw [List.getElem?_append_right (by omega), hlen] at hnext
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hnext
  have hlen_lt : pref.length + 1 < n := by
    have := congrArg List.length h
    simp only [List.length_range, List.length_append, List.length_cons] at this
    omega
  rw [List.getElem?_range (by omega)] at hcur
  rw [List.getElem?_range hlen_lt] at hnext
  cases hcur; cases hnext
  omega

@[grind →]
public theorem list_range_last {n : Nat} {pref : List Nat} {cur : Nat}
    (h : List.range n = pref ++ [cur]) : cur + 1 = n := by
  have hcur : (List.range n)[pref.length]? = (pref ++ [cur])[pref.length]? := by rw [h]
  rw [List.getElem?_append_right (by omega)] at hcur
  simp only [Nat.sub_self, List.getElem?_cons_zero] at hcur
  have hlen : pref.length + 1 = n := by
    have := congrArg List.length h
    simp only [List.length_range, List.length_append, List.length_cons, List.length_nil] at this
    omega
  rw [List.getElem?_range (by omega)] at hcur
  cases hcur
  omega


end Loop

export Loop (list_range_head list_range_next list_range_last)
