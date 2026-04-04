import VCVio.CryptoFoundations.SecExp
import VCVio.OracleComp.ProbCompLift
import VCVio.OracleComp.ProbComp
import VCVio.OracleComp.HasQuery
import VCVio.OracleComp.Coercions.SubSpec
import VCVio.OracleComp.SimSemantics.Append

/-!
# Continuous Key Agreement (CKA)

Formalization of the Continuous Key Agreement (CKA) primitive from:

> Alwen, Coretti, Dodis. "The Double Ratchet: Security Notions, Proofs,
> and Modularization for the Signal Protocol."
> EUROCRYPT 2019. ePrint 2018/1037.

CKA is a synchronous two-party protocol where parties alternate between sender and
receiver roles in ping-pong fashion, deriving a fresh shared key each round.

## Correspondence with the paper

| Paper (Section 4.1)           | Lean                             | Status   |
|-------------------------------|----------------------------------|----------|
| CKA syntax (Def 12)          | `CKAScheme`                      | ✓        |
| k ←$ K                        | `CKAScheme.keygen`               | ✓        |
| CKA-Init-A(k)                | `CKAScheme.initA`                | ✓        |
| CKA-Init-B(k)                | `CKAScheme.initB`                | ✓        |
| CKA-S                         | `CKAScheme.send`                 | ✓        |
| CKA-R                         | `CKAScheme.receive`              | ✓        |
| K (init key space)            | `InitKey`                        | ✓        |
| I (per-round key space)       | `K`                              | ✓        |
| γ (state)                     | `St`                             | ✓        |
| T (message)                   | `CT`                             | ✓        |
| Correctness (Fig 3)          | `CorrectExp`, `PerfectlyCorrect` | ✓        |
| Security game (Fig 3)        | `CKA_Game`                       | Partial  |
| `Adv^CKA_{ror,Δ}` (Def 13)  | `CKA_Advantage`                  | ✓  (1)   |
| CKA from KEM (Sec 4.1.2)    | —                                | TODO     |
| Theorem 2 (KEM → CKA)       | —                                | TODO     |
| CKA from DDH (Sec 4.1.2)    | —                                | TODO     |
| Theorem 3 (DDH → CKA)       | —                                | TODO     |

(1) Simplified: send and receive are coupled (no adversarial message delivery),
    every epoch is challenged (no `t*`), and no corruption oracles (`corr`),
    bad-randomness sends (`send'(r)`), or `Δ_CKA` recovery parameter.
-/

open OracleSpec OracleComp ENNReal

universe u v

/-- A continuous key agreement scheme (Definition 12).

- `InitKey` is the initialization key space (K in the paper).
- `St` is the state space (γ in the paper).
- `CT` is the message space (T in the paper).
- `K` is the per-round key space (I in the paper). -/
structure CKAScheme (m : Type → Type u) [Monad m]
    (InitKey St CT K : Type) where
  /-- `k ←$ K`: sample an initialization key. -/
  keygen : m InitKey
  /-- `CKA-Init-A(k)`: given initialization key `k`, produce initial state
  `γ^A`. -/
  initA : InitKey → m St
  /-- `CKA-Init-B(k)`: given initialization key `k`, produce initial state
  `γ^B`. -/
  initB : InitKey → m St
  /-- `CKA-S`: given state `γ`, produce `(γ', T, I)`. -/
  send : St → m (St × CT × K)
  /-- `CKA-R`: given state `γ` and message `T`, produce `(γ', I)`. -/
  receive : St → CT → m (St × K)

namespace CKAScheme

variable {m : Type → Type v} [Monad m] {InitKey St CT K : Type}
  (cka : CKAScheme m InitKey St CT K)

/-! ## Correctness

The paper says "A CKA scheme is correct if [...] A and B always, i.e., with probability 1,
output the same key in every round." In VCV-io terminology:
- `CorrectExp` is the monadic experiment returning `Bool`.
- `PerfectlyCorrect` is the probability-1 statement (`Pr[= true | ...] = 1`).
These correspond to what the paper simply calls "correct". -/

section Correct

variable [DecidableEq K]

/-- Single-round correctness experiment for a fixed initialization key `k`:
run `CKA-Init-A(k)` and `CKA-Init-B(k)`, then one `CKA-S`/`CKA-R` round,
and check that both parties derived the same key `I`. -/
def CorrectExp (k : InitKey) : m Bool := do
  let stA ← cka.initA k
  let stB ← cka.initB k
  let (_, ct, kS) ← cka.send stA
  let (_, kR) ← cka.receive stB ct
  if kS = kR then return true else return false

/-- A CKA scheme is perfectly correct if for every initialization key,
a single round produces matching keys. -/
def PerfectlyCorrect (runtime : ProbCompRuntime m) : Prop :=
  ∀ k : InitKey, Pr[= true | runtime.evalDist (cka.CorrectExp k)] = 1

/-- Multi-round correctness experiment for a fixed initialization key `k`:
run `CKA-Init-A(k)` and `CKA-Init-B(k)`, then `n` consecutive
`CKA-S`/`CKA-R` rounds checking key agreement each time. -/
def CorrectExpRounds (k : InitKey) (n : ℕ) : m Bool := do
  let stA ← cka.initA k
  let stB ← cka.initB k
  let rec loop : ℕ → St → St → m Bool
    | 0, _, _ => return true
    | i + 1, stS, stR => do
      let (stS', ct, kS) ← cka.send stS
      let (stR', kR) ← cka.receive stR ct
      if kS = kR then loop i stS' stR' else return false
  loop n stA stB

/-- A CKA scheme is perfectly correct for `n` rounds if for every
initialization key, every round produces matching keys. -/
def PerfectlyCorrectRounds
    (runtime : ProbCompRuntime m) (n : ℕ) : Prop :=
  ∀ k : InitKey,
    Pr[= true | runtime.evalDist (cka.CorrectExpRounds k n)] = 1

lemma correctExpRounds_one_eq (k : InitKey) :
    cka.CorrectExpRounds k 1 = cka.CorrectExp k := by
  simp [CorrectExpRounds, CorrectExp, CorrectExpRounds.loop]

lemma perfectlyCorrectRounds_one_iff
    (runtime : ProbCompRuntime m) :
    cka.PerfectlyCorrectRounds runtime 1 ↔
      cka.PerfectlyCorrect runtime := by
  simp [PerfectlyCorrectRounds, PerfectlyCorrect,
    fun k => cka.correctExpRounds_one_eq k]

end Correct

/-! ## CKA Security Game (Real-or-Random) -/

section Security

variable {ι : Type} {spec : OracleSpec ι}
  [SampleableType K] [Inhabited K]

/-- Oracle interface for the CKA adversary.

The adversary issues `send` queries (`Unit →ₒ CT × K`): each triggers a
`CKA-S`/`CKA-R` round and returns the message `T` together with a key
that is either the real `I` or a random sample, depending on `b`. -/
def CKA_oracleSpec
    (_cka : CKAScheme (OracleComp spec) InitKey St CT K) :=
  spec + (Unit →ₒ CT × K)

/-- A CKA adversary interacts with the `send` oracle and outputs a
Boolean guess for the hidden bit `b`. -/
abbrev CKA_Adversary
    (cka : CKAScheme (OracleComp spec) InitKey St CT K) :=
  OracleComp cka.CKA_oracleSpec Bool

/-- Game state maintained by the CKA security experiment. Tracks the
current states `γ^A`, `γ^B`, the epoch counter, and the most recent
real key `I`. -/
structure CKA_GameState (St K : Type) where
  /-- Current state `γ^A`. -/
  stateA : St
  /-- Current state `γ^B`. -/
  stateB : St
  /-- Current epoch (0-indexed, incremented on each send). -/
  epoch : ℕ
  /-- The real key `I` from the most recent `CKA-S`. -/
  lastKey : Option K

/-- Honest oracle for non-challenge epochs: runs `CKA-S`, `CKA-R`,
swaps roles, and returns `(T, I)` with the real key. -/
def honestSendImpl
    {cka : CKAScheme (OracleComp spec) InitKey St CT K}
    : QueryImpl (Unit →ₒ CT × K)
        (StateT (CKA_GameState St K) (OracleComp spec)) :=
  fun () => do
    let gs ← get
    let (stA', ct, kReal) ← liftM (cka.send gs.stateA)
    let (stB', _) ← liftM (cka.receive gs.stateB ct)
    set ({ stateA := stB', stateB := stA',
           epoch := gs.epoch + 1,
           lastKey := some kReal } : CKA_GameState St K)
    return (ct, kReal)

/-- Real-or-random CKA security game (simplified variant of Figure 3).
The first epoch is eagerly sampled and challenged (real-or-random);
subsequent epochs use `honestSendImpl` (always real keys).
The adversary wins if it correctly guesses `b`. -/
def CKA_Game
    {cka : CKAScheme (OracleComp spec) InitKey St CT K}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : cka.CKA_Adversary) : SPMF Bool :=
  runtime.evalDist do
    let k ← cka.keygen
    let stA ← cka.initA k
    let stB ← cka.initB k
    let b ← runtime.liftProbComp ($ᵗ Bool)
    -- Eagerly compute the first epoch
    let (stA', ct₀, kReal₀) ← cka.send stA
    let (stB', _) ← cka.receive stB ct₀
    let kOut₀ ← if b then pure kReal₀
      else runtime.liftProbComp ($ᵗ K)
    -- Post-first-epoch state (swapped for ping-pong)
    let postState : CKA_GameState St K :=
      { stateA := stB', stateB := stA',
        epoch := 1, lastKey := some kReal₀ }
    -- Oracle: first query returns precomputed challenge,
    -- subsequent queries use honest CKA operations.
    let sendImpl : QueryImpl (Unit →ₒ CT × K)
        (StateT (Bool × CKA_GameState St K)
          (OracleComp spec)) :=
      fun () => do
        let (isFirst, gs) ← get
        if isFirst then do
          set (false, postState)
          return (ct₀, kOut₀)
        else do
          let (result, gs') ← liftM
            ((honestSendImpl (cka := cka) ()).run gs)
          set (false, gs')
          return result
    let baseImpl : QueryImpl spec
        (StateT (Bool × CKA_GameState St K)
          (OracleComp spec)) :=
      (HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp spec)).liftTarget _
    let fullImpl : QueryImpl cka.CKA_oracleSpec
        (StateT (Bool × CKA_GameState St K)
          (OracleComp spec)) :=
      baseImpl + sendImpl
    let initState : Bool × CKA_GameState St K :=
      (true, { stateA := stA, stateB := stB,
               epoch := 0, lastKey := none })
    let (b', _) ← (simulateQ fullImpl adversary).run initState
    return (b == b')

/-- CKA distinguishing advantage `Adv^CKA_{ror,Δ}(A)` (Definition 13,
simplified without `Δ`): the bias of the single-game experiment. -/
noncomputable def CKA_Advantage
    {cka : CKAScheme (OracleComp spec) InitKey St CT K}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : cka.CKA_Adversary) : ℝ :=
  (CKA_Game runtime adversary).boolBiasAdvantage

end Security

end CKAScheme
