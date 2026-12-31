# Velvet Loop Elaboration

Quick reference for Lean's (v4.37.1) `do` loop elaboration (`Lean/Elab/BuiltinDo/For.lean`, `Repeat.lean`) and Velvet's version in [`Velvet/Core/Loop/Elaboration.lean`](../Velvet/Core/Loop/Elaboration.lean).

## Running example

```lean
method countInt (n : Nat) (stop : Nat) returns (res : Int)
  ensures True
do
  let mut i : Nat := 0
  let mut seen := 0          -- type is `?α` until `return seen`
  while i < n
    invariant bound : i ≤ n
    decreasing n - i
    done_with fin : i = n
  do
    if i = stop then return -1
    seen := seen + 1
    i := i + 1
  return seen                -- fixes `?α := Int`
```

---

## Overview

```text
1. Macro expansion (before `do` elaboration / `(← …)` hoisting)
   while cond [clauses] do body
     ↦ velvet_while% [clauses] do (if cond then body else break)   -- Lean: `repeat` → `for _ in Loop.mk`
   (Unannotated `for` and total `while` delegate back to Lean; partial `while` stays in Velvet.)

2. State tuple (`elabLoop`)
   info ← inferControlInfoSeq body                                 -- reassigned `mut` vars + `returnsEarly`
   preS := (none, i, seen) : σ := Option Int × (Nat × ?α)          -- leading `Option` slot only if `returnsEarly`

3. Loop body (`elabLoop`)
   [Velvet] name `h_loop : cond` (`while`) / always bind `h_mem : x ∈ xs` (`for`)
   body ← fun __u (__s : σ) =>
     unpack __s into `let` bindings (`bindMutVarsFromTuple`)
     elabDoSeq body  (continue ↦ .yield, break ↦ .done (none,…), return e ↦ .done (some e,…))
     [Velvet] Term.synthesizeSyntheticMVars (postpone := .yes)     -- Lean skips these two lines
     [Velvet] instantiateMVars body

4. Gadget call & clauses (`LoopApp.mkCall`)
   [Velvet] pass `(Pred := info.pred)` + fresh holes `?cᵢ`, then postpone clauses with `Term.postponeElabTerm`
   (Lean leaves `Pred` implicit as `?Pred`, so `match` in the clauses postpones on its own.)

5. Post-loop continuation (`elabLoop`)
   forIn >>= fun (__s : σ) =>
     unpack __s; match __r with | some r => pure r | none => pure seen   -- unifies `?α := Int`
   (Now the postponed clauses from Step 4 elaborate with `seen : Int`.)

6. Post-elaboration (Lean) & `vcgen`
   Meta.letToHave                                                  -- nondependent `let`s → `have`s
   vcgen: substitutes `let`s (inlines value, drops name), keeps `have`s as local variables in the VC context
```

---

## Key Velvet steps

### 1. Macro expansion (`doWhileVelvet` → `velvet_while%`)

```lean
macro_rules
  | `(doElem| while $[$hcond : ]? $cond ... do $body) => ...
    `(doElem| velvet_while% ... do if $cond then $body else break)
```

Macros run *before* Lean's `do` elaborator hoists nested actions `(← …)`. Without this, `while (← get) < 3 do ...` hoists `let x ← get` *outside* the loop and checks a stale `x` forever ([PR #32](https://github.com/verse-lab/velvet/pull/32)). Later, `elabDoWhileVelvet` rewrites `if i < n` to `if h_loop : i < n` so VCs always get the condition hypothesis.

### 2. Solving pending instances before closing the body (`elabLoop`)

```lean
private meta def elabLoop ... : DoElabM Expr := do
  ...
  let body ← withLocalDeclsD binders ... do
    mkLambdaFVars (xh.push loopS) <| ← do
    bindMutVarsFromTuple loopMutVarNames loopS.fvarId! do
    ...
    let body ← elabDoSeq body ...
    Term.synthesizeSyntheticMVars (postpone := .yes)   -- solve known instances BEFORE closing
    instantiateMVars body
```

On `countInt`, just before `mkLambdaFVars` closes `body`:

```lean
fun __u (__s : Option Int × (Nat × ?α)) =>
  let __s := __s.snd; let i := __s.fst; let seen := __s.snd
  if h_loop : i < n then
    if i = stop then pure (ForInStep.done (some (-1), i, seen))
    else
      let seen := seen + 1      -- `?inst₀ : OfNat ?α 1` (`?α` unknown → stays pending)
      let i    := i + 1         -- `?inst₁ : OfNat Nat 1` (`Nat` known → solved HERE)
      pure (ForInStep.yield (none, i, seen))
  else pure (ForInStep.done (none, i, seen))
```

- **Why:** if `?inst₁` stays unsolved when `mkLambdaFVars` closes the body, Lean abstracts `i` and `h_loop : i < n` out of `?inst₁`, leaving:
  ```lean
  (have i := __s.fst; fun h_loop __r => instOfNatNat 1) h_loop ()
  -- inner `h_loop` has type `__s.fst < n`, outer `h_loop` has type `i < n`
  ```
  Those only match if outer `i` unfolds to `__s.fst`, so `Meta.letToHave` must keep `let i := __s.fst` instead of converting it to `have i := __s.fst`.
- **Effect on VCs:** when `vcgen` unfolds a definition, it **substitutes `let`s** (pasting their value at every use and dropping the variable) and **keeps `have`s as local variables** in the VC context (unless tiny, like a variable or literal). So a `let` degrades VCs from `i : Nat := i✝ + 1` to `i : Nat := (i✝, seen✝).fst + 1`.
- **Why `postpone := .yes`:** solves instances whose types are already known (`?inst₁`) without applying default instances, so `seen : ?α` stays polymorphic. (`for`'s `h_mem : x ∈ xs` doesn't mention loop vars, so it doesn't trigger this.)

### 3. Fixing `Pred` & postponing clauses (`LoopApp.mkCall`)

```lean
private meta def LoopApp.mkCall (g : LoopApp) (gadget : Name) (args clauses : Array Term) : DoElabM Expr := do
  let holes ← clauses.mapM fun _ => mkFreshExprMVar none
  ... -- build `gadget (Pred := info.pred) args* holes*`
  let e ← Term.elabTermEnsuringType call (mkApp (← read).monadInfo.m g.σ)
  (holes.zip clauses).forM fun (hole, clause) => do
    let v ← Term.postponeElabTerm clause (← instantiateMVars (← inferType hole))
    unless ← isDefEq hole v do ...
  return e
```

On `countInt`:

```lean
-- Gadget call with explicit `Pred` and fresh holes (clauses take `(i, seen)` only, not `Option Int`):
Loop.Gadget.whileLoopTotalReturning (Pred := Prop) (none, i, seen) body ?inv ?done ?dec

-- Clauses queued via `postponeElabTerm` until after `return seen` fixes `?α := Int`:
?inv  := postpone (fun ⟨i, seen⟩ => ⌜⟪bound : i ≤ n⟫⌝)
?done := postpone (some fun ⟨i, seen⟩ => ⌜⟪bound : i ≤ n⟫⌝ ⊓ ⌜⟪fin : i = n⟫⌝)
?dec  := postpone (Ghost.mk fun ⟨i, seen⟩ => ⟪termination : n - i⟫)
```

- **Why:** Velvet passes `(Pred := info.pred)` so nested loops don't leave an unreduced `?Pred` redex for `vcgen`. But `fun ⟨i, seen⟩ => ...` desugars to a `match`, and Lean's `match` calls `synthesizeSyntheticMVarsUsingDefault` when it finishes.
  - Lean's `ForInApp.mkCall` leaves `Pred` as `?Pred`, so `match` postpones automatically.
  - Velvet already knows `Pred := Prop`, so without `postponeElabTerm`, `match` would run right after the loop and default `seen : ?α` to `Nat` before Step 5 sees `return seen : Int`.

---

## Final elaborated term (`countInt`)

After Step 5 (`return seen` unifies `?α := Int`), the postponed clauses elaborate, and Step 6 (`Meta.letToHave`) turns all nondependent `let`s into `have`s:

```lean
def countInt : Nat → Nat → DivM Int := fun n stop =>
  have i := 0; have seen := 0
  do
  let __s ← Loop.Gadget.whileLoopTotalReturning (none, i, seen)
      (fun __u __s =>
        have __s := __s.snd; have i := __s.fst; have seen := __s.snd
        if h_loop : i < n then
          if i = stop then pure (ForInStep.done (some (-1), i, seen))
          else have seen := seen + 1; have i := i + 1; pure (ForInStep.yield (none, i, seen))
        else pure (ForInStep.done (none, i, seen)))
      (fun x => match x with | (i, seen) => ⌜⟪bound : i ≤ n⟫⌝)
      (some fun x => match x with | (i, seen) => Lean.Order.meet ⌜⟪bound : i ≤ n⟫⌝ ⌜⟪fin : i = n⟫⌝)
      (Ghost.mk fun x => match x with | (i, seen) => ⟪termination : n - i⟫)
  have __r : Option Int := __s.fst
  have __s : Nat × Int := __s.snd
  have seen : Int := __s.snd
  match __r with | some r => pure r | none => pure seen
```

---

## Differences at a glance

| | Lean (`BuiltinDo/For.lean`, `Repeat.lean`) | Velvet (`Velvet/Core/Loop/Elaboration.lean`) |
|---|---|---|
| `while` macro | `while` → `repeat` → `for _ in Lean.Loop.mk` | `while` → `velvet_while%` (avoids `(← …)` hoisting, [PR #32](https://github.com/verse-lab/velvet/pull/32)) |
| Condition / membership | Named only if user writes `h :` | `while` always names `h_loop`; `for` always uses `ForIn'` + `h_mem` |
| Gadgets | 5 (`Lean.Loop` only; `Option γ` in `inv` via `_`) | 8 (`Lean.Loop` or `PartialLoop`; `*Returning` hides `Option γ`; `for` classifies pure-state vs `done_with`) |
| Closing body | `mkLambdaFVars` directly (`while h : …` can stay `let`) | `synthesizeSyntheticMVars (postpone := .yes)` first → keeps `have`s |
| Loop clauses | `Pred` implicit → `match` postpones on its own | `Pred` explicit → clauses postponed via `Term.postponeElabTerm` |

**Remaining edge case (shared with Lean):** a mutable variable touched *only* by numerals throughout the loop (`let mut i := 0`, `if i < 5`, `i := i + 1`) still has type `?α` when the body closes, so `Decidable (i < 5)` gets abstracted into `Decidable (__s.snd < 5)` and `i` stays a `let`. Writing `let mut i : Nat := 0` avoids it.
