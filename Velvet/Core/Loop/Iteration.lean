module

universe u v w

@[expose] public section

/-- `exit` on `.done`, `next` on `.yield`. As a postcondition of one iteration: what must hold when
the loop stops, and what must hold when it goes round again. -/
@[reducible] protected def ForInStep.elim {β : Type u} {γ : Type w} (exit next : β → γ) :
    ForInStep β → γ
  | .done b => exit b
  | .yield b => next b

namespace Loop

/-- One iteration of the loop body, then the loop again from the new state (or stop). -/
abbrev unrollOnce {m : Type u → Type v} [Monad m] {ρ : Type} [ForIn m ρ Unit] (r : ρ) {β : Type u}
    (b : β) (f : Unit → β → m (ForInStep β)) : m β :=
  f () b >>= fun x => match x with
    | .done v => pure v
    | .yield v => ForIn.forIn r v f

end Loop

end
