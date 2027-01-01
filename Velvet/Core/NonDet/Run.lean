module

public import Velvet.Core.NonDet.Defs
public import Velvet.Core.Loop.Gadgets
public import Velvet.Core.ComputableBot

open Lean.Order

universe u v

@[expose] public section

namespace NonDetT

/-- Execute a non-deterministic computation by resolving non-deterministic choices
using their `Findable` witnesses. If a choice predicate is empty, returns bottom.

This acts as the canonical ITree / Freer effect handler, interpreting:
- `.pure x`: to `Pure.pure x`
- `.vis x f`: by executing base effect `x` in `m` and continuing with handler `f`
- `.pickCont`: by querying the runtime witness finder `find ()`
- `.repeatCont`: by running loop iterations in `m`
-/
public def run {mode : NondetMode} {m : Type u → Type v} [Monad m] [ComputableBot m]
    [∀ γ, CCPO (m γ)] [MonoBind m]
    {α : Type u} : NonDetT mode m α → m α
  | .pure x => Pure.pure x
  | .vis x f => x >>= (fun y => (f y).run)
  | @NonDetT.pickCont _ _ _ _ _ wf f =>
    match wf.find () with
    | none => ComputableBot.bot
    | some x => (f x).run
  | .repeatCont init f cont =>
    Loop.forIn.loop (fun _ x => (f x).run) init >>= (fun x => (cont x).run)

@[simp]
public theorem run_pure {mode : NondetMode} {m : Type u → Type v} [Monad m] [ComputableBot m]
    [∀ γ, CCPO (m γ)] [MonoBind m]
    {α : Type u} (x : α) :
    (NonDetT.pure (mode := mode) (m := m) x).run = Pure.pure x := by
  rw [NonDetT.run]

@[simp]
public theorem run_vis {mode : NondetMode} {m : Type u → Type v} [Monad m] [ComputableBot m]
    [∀ γ, CCPO (m γ)] [MonoBind m]
    {α β : Type u} (x : m β) (f : β → NonDetT mode m α) :
    (NonDetT.vis x f).run = x >>= (fun y => (f y).run) := by
  rw [NonDetT.run]

@[simp]
public theorem run_pickCont {mode : NondetMode} {m : Type u → Type v} [Monad m] [ComputableBot m]
    [∀ γ, CCPO (m γ)] [MonoBind m]
    {α τ : Type u} (p : τ → Prop) [wf : Findable p] (f : τ → NonDetT mode m α) :
    (NonDetT.pickCont τ p f).run =
      match wf.find () with
      | none => ComputableBot.bot
      | some x => (f x).run := by
  rw [NonDetT.run]

@[simp]
public theorem run_repeatCont {mode : NondetMode} {m : Type u → Type v} [Monad m] [ComputableBot m]
    [∀ γ, CCPO (m γ)] [MonoBind m]
    {α β : Type u} (init : β) (f : β → NonDetT mode m (ForInStep β)) (cont : β → NonDetT mode m α) :
    (NonDetT.repeatCont init f cont).run =
      Loop.forIn.loop (fun _ x => (f x).run) init >>= (fun x => (cont x).run) := by
  rw [NonDetT.run]

end NonDetT

end
