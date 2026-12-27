# Algebraic Effects & Trace-Verified IO in Velvet

`Velvet.Core.FreerMonad.IO` (`Effectful`) adds trace-verified IO and algebraic effects to Velvet in a single core file (~740 LOC), with **zero new typeclasses** and **zero changes to Velvet's core or frontend**.

Programs are plain `FreerMonad` computations. Verification is extrinsic (standard Velvet `method` + `prove_correct ... by velvet_vcgen [...] with finish`), trace history is `Ghost` (erased at runtime), and verified programs execute directly in real Lean `IO` (or any other `WPPartial` base monad such as `Option`).

---

## Core Concepts

### 1. `EffectSpec Op Ev` — Interface Contract
Defines what operations exist (`Op`), what event each operation logs to the ghost trace (`Ev`), when a call is legal (`pre`), and what the environment promises about the reply (`post`):

```lean
structure EffectSpec (Op : Type → Type) (Ev : Type) where
  log  : ∀ {α : Type}, Op α → α → Ev
  pre  : List Ev → ∀ {α : Type}, Op α → Prop
  post : List Ev → ∀ {α : Type}, (o : Op α) → α → Prop
```

Interfaces are completely application-agnostic (`sys` knows nothing about `cat`; `tcp` knows nothing about HTTP or Redis).

> **Tips for `grind` / VCGen:**
> - Define interfaces with `def` (not `abbrev`) and add 1-line `@[simp, grind =]` projection lemmas for `log`, `pre`, and `post`.
> - Write all constructors explicitly in step functions (`fdStep`, `connStep`) rather than wildcards `_`, so Lean generates side-condition-free equation lemmas.

### 2. `EffectfulProg I` — Plain Verified Programs
`EffectfulProg I` is a `FreerMonad` whose `WPMonad` uses `TraceModel Ev := StateT (List Ev) Option`:
- `requires (h : List Ev) => ...` and named `ensures name : (fun h : List Ev => ...)` inspect the ghost trace `h`.
- A single `signals` clause controls termination (`signals False` = total correctness; `signals True` = partial / may diverge).
- `call o` issues an operation (`call_spec_plain` checks `I.pre`, gives you `I.post`, and appends `I.log o r` to `h`).
- `snapshot` reads the ghost trace `Ghost (List Ev)` inside a method (erased at runtime).

### 3. `Every P` — Per-Event Trace Rules
Instead of writing whole-trace grammars and separate prefix inductives, express per-event safety directly:

```lean
def Every {Ev : Type} (P : List Ev → Ev → Prop) (h : List Ev) : Prop :=
  ∀ h' e suf, h = h' ++ e :: suf → P h' e

@[simp, grind =] theorem Every.append : Every P (h ++ [e]) = (Every P h ∧ P h e)
```

Whenever a trace extends by `e`, `Every P (h ++ [e])` splits automatically into `Every P h ∧ P h e`.

### 4. `Maintaining inv I` & `Always` — Per-Step Safety on Unbounded Runs
When a program may run forever (`cat /dev/zero`, `unboundedHttpServer`), `ensures` alone is not reached on a diverging run.

- **`Maintaining inv I`** is a phantom-indexed alias for `EffectfulProg I` (definitionally the same runtime type — zero overhead or conversion in `run`/`execIO`) whose `WP` checks `inv (h ++ [I.log o r])` after every `call`.
- **`Always.of_triple`** extracts coinductive `Always inv` from any `Triple` proved in `Maintaining inv I`, giving:
  - `Always.inv_of_reaches`: `inv h'` holds at every reachable step of the program tree (`Reaches`).
  - `Always.pre_of_reaches`: `I.pre h' o` holds at every reachable syscall of the program tree.

*(Note: `Always` / `Reaches` proves safety over the `EffectfulProg` syntax tree rather than connecting a diverging compiled `IO` run to `Reaches`.)*

### 5. `Handler m I` — Executing in `IO` or Any `WPMonad`
A `Handler m I` interprets `Op` in any base monad `m` with `[WPMonad m Prop EPred]`, `[∀ α, CCPO (m α)]`, `[MonoBind m]`:

```lean
structure Handler (m : Type → Type) {EPred : Type} [Assertion EPred] [Monad m]
    [WPMonad m Prop EPred] {Op : Type → Type} {Ev : Type} (I : EffectSpec Op Ev) where
  State    : Type
  init     : State
  Inv      : State → List Ev → Prop := fun _ _ => True
  inv_init : Inv init [] := by trivial
  exec     : ∀ {α : Type}, State → (o : Op α) → m (α × State)
  epost    : EPred
  exec_ok  : ∀ {α : Type} s h (o : Op α), Inv s h → I.pre h o →
    wp (exec s o) (fun r => I.post h o r.1 ∧ Inv r.2 (h ++ [I.log o r.1])) epost
```

- `execIO hdl prog` runs in real Lean `IO` (with `h` erased via `Ghost`).
- `runTrace hdl prog` keeps the concrete `List Ev` trace (useful for pure mock handlers in `#eval`).
- **Soundness theorems:**
  - `adequate` / `run_sound`: fully generic over **any** base monad `m` (`IO`, `Option`, `ExceptT`, …).
  - `runIO_sound`: specializes `run_sound` to Lean's `IO` (`.ok` satisfies `post`; `.error` is only a handler stop or divergence).
  - `runIO_total`: specializes `runIO_sound` to `signals False` programs on non-throwing `IO` handlers, proving the run succeeds (`.ok`) and satisfies `post` in Lean's `IO` model. *(Note: in real OS execution, blocking syscalls like `accept` still wait for clients.)*

### 6. Composing Interfaces (`EffectSpec.sum` & `Handler.sumIO`)
Combine two independent interfaces without modifying either:
- `I₁.sum I₂ : EffectSpec (SumOp Op₁ Op₂) (Ev₁ ⊕ Ev₂)` — each side's `pre`/`post` sees only its projected events (`lefts h` / `rights h`).
- `Handler.sum h₁ h₂` / `Handler.sumIO h₁ h₂` — pairs their runtime states and invariants automatically.

---

## The Four Invariants (At a Glance)

| Concept | Where it lives | Purpose |
|---|---|---|
| `EffectSpec.pre` / `post` | `Sys.lean`, `Tcp.lean` | Generic OS/API rules shared by all programs (e.g. only read open fds). |
| `Handler.Inv s h` | `realSys`, `realTcp` | Links concrete runtime state `s` (e.g. fd table) to ghost trace `h`. Proved once by handler author. |
| `while ... invariant P` | Inside a `method` body | Loop-head invariant holding at the start of each iteration. |
| `Maintaining inv I` | Type of unbounded `method` | Per-step trace invariant checked after every `call` (yields `Always inv`). Not needed for fuel-bounded / terminating methods. |

---

## Examples Included

| File | Interfaces | Verified Guarantees |
|---|---|---|
| `Velvet/Examples/IO/Sys.lean` | `sys` | Unix fd lifecycle (`0..2` open, fresh fds ≥ 3) + `realSys` (`IO`). |
| `Velvet/Examples/IO/Tcp.lean` | `tcp` | TCP socket lifecycle (`unused → open → closed`) + `realTcp` (`Std.Internal.UV.TCP`). |
| `Velvet/Examples/IO/Cat.lean` | `sys` | `cat_run_io` (`r = .ok () → output h = input h ∧ atEof h`, and `NoFiles h`), `cat_always_faithful` (`output h <+: input h` and `Every (CatStep path)` at every step), `cat_safe_fds`. |
| `Velvet/Examples/IO/HttpServer.lean` | `tcp` | `fuelHttpServer_run_io` (default 100k fuel: `Every HttpRule` + `NoneOpen`); `unboundedHttpServer_every_send_matches_route` & `unboundedHttpServer_safe_sockets` on the unbounded server tree. |
| `Velvet/Examples/IO/KvServer.lean` | `tcp` | `kvServer_run_io` (default 100k fuel: `Every KvRule`, `finalStore = replayStore h`, `NoneOpen`). |
| `Velvet/Examples/IO/StaticFileServer.lean` | `tcp.sum sys` | `staticFileServer_run_io` (default 100k fuel, read-to-EOF up to `maxChunks`: `Every (SafeOpen root)`, `NoFiles`, `NoneOpen`). |
