module

public import Velvet.Core.ComputableBot.Defs
public import Velvet.Core.DivM

open Lean.Order

universe u v

@[expose] public section

public instance : ComputableBot Option where
  bot := none

public instance : ComputableBot DivM where
  bot := .div

public instance [ComputableBot m] : ComputableBot (ReaderT ρ m) where
  bot := fun _ => ComputableBot.bot

public instance [ComputableBot m] : ComputableBot (StateT σ m) where
  bot := fun _ => ComputableBot.bot

public instance [ComputableBot m] : ComputableBot (ExceptT ε m) where
  bot := ExceptT.mk ComputableBot.bot

/-- Pointwise function-order bottom is the constant bottom function. -/
theorem pi_bot_eq {α : Sort u} {β : α → Sort v} [∀ x, CCPO (β x)] :
    (Lean.Order.bot : ∀ x, β x) = fun _ => Lean.Order.bot := by
  apply PartialOrder.rel_antisymm
  · exact bot_le _
  · intro x
    exact bot_le ((Lean.Order.bot : ∀ x, β x) x)

public instance : LawfulComputableBot Option where
  bot_eq := PartialOrder.rel_antisymm FlatOrder.rel.bot (bot_le _)

public instance : LawfulComputableBot DivM where
  bot_eq := PartialOrder.rel_antisymm FlatOrder.rel.bot (bot_le _)

public instance [∀ α, CCPO (m α)] [ComputableBot m] [LawfulComputableBot m] :
    LawfulComputableBot (ReaderT ρ m) where
  bot_eq := by
    intro α
    rw [pi_bot_eq]
    funext r
    dsimp [ComputableBot.bot]
    rw [LawfulComputableBot.bot_eq (m := m)]

public instance [∀ α, CCPO (m α)] [ComputableBot m] [LawfulComputableBot m] :
    LawfulComputableBot (StateT σ m) where
  bot_eq := by
    intro α
    rw [pi_bot_eq]
    funext s
    dsimp [ComputableBot.bot]
    rw [LawfulComputableBot.bot_eq (m := m)]

public instance [∀ α, CCPO (m α)] [ComputableBot m] [LawfulComputableBot m] :
    LawfulComputableBot (ExceptT ε m) where
  bot_eq := by
    intro α
    exact LawfulComputableBot.bot_eq (m := m)

end
