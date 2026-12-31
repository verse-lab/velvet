module

public import Init.Internal.Order.Basic

open Lean.Order

universe u v

@[expose] public section

/-- An executable bottom element, returned when a non-deterministic choice has no witness.
`Lean.Order.bot` cannot be run: it is a `Classical.choose`. -/
public class ComputableBot (m : Type u → Type v) where
  bot {α : Type u} : m α

/-- `bot` is the bottom of the monad's `CCPO`. -/
public class LawfulComputableBot (m : Type u → Type v) [∀ α, CCPO (m α)] [ComputableBot m] where
  bot_eq : ∀ {α : Type u}, ComputableBot.bot (m := m) (α := α) = Lean.Order.bot

end
