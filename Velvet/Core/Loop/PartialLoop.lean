module

universe u v

namespace Loop

/-- A `while` loop as a least fixed point (`partial_fixpoint`), for any monad with a `CCPO`. -/
@[expose, specialize] public def forIn.loop {β : Type u} {m : Type u → Type v}
    [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (f : Unit → β → m (ForInStep β)) (b : β) : m β := do
    match ← f () b with
      | ForInStep.done b  => pure b
      | ForInStep.yield b => forIn.loop f b
  partial_fixpoint

public structure PartialLoop where
  mk ::

public instance instForInPartialLoopOfCCPO {m : Type u → Type v}
    [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] :
    ForIn m PartialLoop Unit where
  forIn _ init f := forIn.loop f init

public theorem PartialLoop.forIn_mk_eq {β : Type u} {m : Type u → Type v}
    [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    {b : β} {f : Unit → β → m (ForInStep β)} :
    ForIn.forIn PartialLoop.mk b f = (do
      match ← f () b with
      | .done v => pure v
      | .yield v => ForIn.forIn PartialLoop.mk v f) :=
  forIn.loop.eq_def f b

end Loop
