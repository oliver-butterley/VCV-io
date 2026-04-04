/-
Copyright (c) 2026 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley
-/
import Examples.CKA.Defs
import Examples.CKA.Lemmas
import VCVio.CryptoFoundations.KeyEncapMech
import VCVio.ProgramLogic.Tactics.Relational

/-!
# CKA from KEMs (Section 4.1.2)

Construction of a CKA scheme from any key-encapsulation mechanism,
following Section 4.1.2 of Alwen–Coretti–Dodis (ePrint 2018/1037).

## Correspondence with the paper

| Paper                        | Lean                        | Status |
|------------------------------|-----------------------------|--------|
| CKA from KEM (Sec 4.1.2)   | `kemCKA`                     | ✓      |
| Theorem 2 (KEM → CKA)      | `kemCKA_secure`              | sorry  |
| Reduction (Thm 2 proof)     | `kemCKA_IND_CPA_reduction`   | ✓      |
-/

open OracleSpec OracleComp ENNReal

universe u v

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}

section kemCKA

variable [Inhabited PK] [Inhabited SK] [Inhabited K] [Inhabited C]

/-- CKA scheme built from a KEM (Section 4.1.2). -/
def kemCKA (kem : KEMScheme (OracleComp spec) K PK SK C) :
    CKAScheme (OracleComp spec) (PK × SK) (PK ⊕ SK) (C × PK) K
    where
  keygen := kem.keygen
  initA := fun ⟨pk, _⟩ => return Sum.inl pk
  initB := fun ⟨_, sk⟩ => return Sum.inr sk
  send := fun
    | .inl pk => do
      let (c, kI) ← kem.encaps pk
      let (pk', sk') ← kem.keygen
      return (.inr sk', (c, pk'), kI)
    | .inr _ => return (.inr default, default, default)
  receive := fun
    | .inr sk, (c, pk') => do
      let kOpt ← kem.decaps sk c
      return (.inl pk', kOpt.getD default)
    | .inl _, _ => return (.inl default, default)

end kemCKA

/-! ## Theorem 2: KEM IND-CPA Security → CKA Security -/

section Theorem2

variable [Inhabited PK] [Inhabited SK] [Inhabited K] [Inhabited C]
  [SampleableType K]

variable (kem : KEMScheme (OracleComp spec) K PK SK C)

/-- The KEM IND-CPA adversary constructed from a CKA adversary against
`kemCKA kem` (Theorem 2). `postChallenge` receives `(c*, k*)` from
the KEM game and simulates the CKA adversary: the first send query
returns `((c*, pk'), k*)` with a freshly generated `pk'`, and
subsequent queries use honest KEM operations. -/
def kemCKA_IND_CPA_reduction
    (adversary : (kemCKA kem).CKA_Adversary) :
    kem.IND_CPA_Adversary where
  State := Unit
  preChallenge := fun _pk => pure ()
  postChallenge := fun () cStar kStar => do
    let ⟨pk', sk'⟩ ← kem.keygen
    let postFirstEpoch : CKAScheme.CKA_GameState (PK ⊕ SK) K :=
      { stateA := .inl pk', stateB := .inr sk',
        epoch := 1, lastKey := some kStar }
    let sendImpl : QueryImpl (Unit →ₒ (C × PK) × K)
        (StateT (Bool × CKAScheme.CKA_GameState (PK ⊕ SK) K)
          (OracleComp spec)) :=
      fun () => do
        let (isFirst, gs) ← get
        if isFirst then do
          set (false, postFirstEpoch)
          return ((cStar, pk'), kStar)
        else do
          let (result, gs') ← liftM
            ((CKAScheme.honestSendImpl (cka := kemCKA kem) ()).run gs)
          set (false, gs')
          return result
    let baseImpl : QueryImpl spec
        (StateT (Bool × CKAScheme.CKA_GameState (PK ⊕ SK) K)
          (OracleComp spec)) :=
      (HasQuery.toQueryImpl (spec := spec)
        (m := OracleComp spec)).liftTarget _
    let fullImpl : QueryImpl (kemCKA kem).CKA_oracleSpec
        (StateT (Bool × CKAScheme.CKA_GameState (PK ⊕ SK) K)
          (OracleComp spec)) :=
      baseImpl + sendImpl
    let (b', _) ← (simulateQ fullImpl adversary).run
      (true, { stateA := .inl default, stateB := .inr default,
               epoch := 0, lastKey := none })
    return b'

/- The two games produce the same `SPMF Bool`.

Both games sample `(pk, sk) ← Gen` then `b ← Bool`. After that:
- **CKA game**: runs `simulateQ` where the first oracle query lazily
  computes `Enc(pk)`, `Gen`, `Dec(sk, c)`, and returns the key as
  real-or-random based on `b`.
- **KEM game**: eagerly samples `Enc(pk)`, `$ᵗ K`, then passes
  `k* = if b then kReal else kRand` to `postChallenge`, which runs
  `simulateQ` returning `(c*, k*)` on the first query.

The distributional equality holds because independent samples commute
and `(if b then pure kReal else $ᵗ K)` has the same distribution as
`($ᵗ K >>= fun kRand => pure (if b then kReal else kRand))`.

### Why the remaining `sorry` is true

After unfolding both games (`simp only [CKA_Game, IND_CPA_Game, ...]`),
both sides share:
- `kem.keygen` for the initial keypair,
- `$ᵗ Bool` for the hidden bit `b`,
- `kem.encaps pk` for the challenge ciphertext,
- `kem.keygen` for the fresh epoch-1 keypair `(pk', sk')`,
- `honestSendImpl` for all subsequent oracle queries.

They differ only in:
1. **Dead computations**: the CKA game calls `kem.decaps sk c` (result
   discarded); the KEM game samples `$ᵗ K` (result discarded when
   `b = true`). Discarding a no-fail computation doesn't affect the
   output distribution.
2. **Sampling order**: the KEM game samples `$ᵗ K` and `kem.keygen`
   before `simulateQ`; the CKA game does the conditional key inline.
   Independent samples commute.
3. **Initial `simulateQ` state**: CKA uses `{inl pk, inr sk}`, the
   reduction uses `{inl default, inr default}`. Both have
   `isFirst = true`, so the first oracle query ignores the inner
   state entirely (it just sets `postState`). The inner state is dead.
4. **First-query key**: CKA returns `kReal` (b=true) or fresh `$ᵗ K`
   (b=false); the reduction returns `if b then kReal else kRand` where
   `kRand ← $ᵗ K`. Same distribution.

### Approaches tried and obstacles encountered

**Approach 1: `congr` through `runtime.evalDist`.**
`congr 1` strips `runtime.evalDist`, leaving an `OracleComp` equality.
But the two programs are structurally different free monad trees (the
CKA game branches on `b` before `simulateQ`; the reduction has one
`simulateQ` with `if b then ... else ...` inside). Free monad equality
is syntactic, so this approach fails.

**Approach 2: `evalDist_ext` for pointwise probability.**
The existing `evalDist_ext` lemma requires `evalDist mx = evalDist mx'`
where `evalDist` is from the `HasEvalSPMF` typeclass. But our goal has
`runtime.evalDist` which is `runtime.toSPMFSemantics.evalDist` — a
bundled semantics, not the typeclass version. `evalDist_ext` doesn't
unify with this form.

**Approach 3: `PMF.ext` on the `SPMF` values.**
After `change` to expose `runtime.toSPMFSemantics.evalDist`, `PMF.ext`
successfully reduces to pointwise `ℝ≥0∞` equality. However, the
resulting goal `(runtime.toSPMFSemantics.evalDist X) z = ...` cannot
use `probOutput_bind_congr'` or `probOutput_bind_bind_swap` because
those lemmas work with `Pr[= x | mx]` which uses `HasEvalSPMF`, not
the bundled `SPMFSemantics`.

### What would close the proof

Any of the following would suffice:

1. **A `ProbCompRuntime.evalDist_ext` lemma** relating the bundled
   `runtime.evalDist` to `Pr[= x | ...]` from `HasEvalSPMF`, e.g.:
   ```
   lemma ProbCompRuntime.evalDist_ext (h : ∀ x, Pr[= x | mx] = Pr[= x | my]) :
       runtime.evalDist mx = runtime.evalDist my
   ```

2. **A coherence lemma** showing `runtime.toSPMFSemantics.evalDist mx`
   equals `evalDist mx` (from `HasEvalSPMF`), so the existing
   `probOutput_bind_*` infrastructure applies.

3. **Working at the `PMF (Option Bool)` level** without `Pr` notation,
   using `SPMF.bind_apply_eq_tsum` and tsum manipulation directly.
   Feasible but very tedious.

4. **Using `relTriple_simulateQ_run`** from `ProgramLogic.Relational`
   with a state relation capturing the equivalence. This would need
   the two oracle impls to be stated over the same outer monad, which
   requires the coherence from item 2.
-/

set_option maxHeartbeats 800000 in
lemma kemCKA_game_eq_kem_game
    [spec.Fintype] [spec.Inhabited]
    (runtime : ProbCompRuntime (OracleComp spec))
    (hrt : runtime.toSPMFSemantics =
      SPMFSemantics.ofHasEvalSPMF (OracleComp spec))
    (adversary : (kemCKA kem).CKA_Adversary) :
    CKAScheme.CKA_Game runtime adversary =
      KEMScheme.IND_CPA_Game runtime
        (kemCKA_IND_CPA_reduction kem adversary) := by
  simp only [CKAScheme.CKA_Game, KEMScheme.IND_CPA_Game,
    kemCKA_IND_CPA_reduction, kemCKA, pure_bind,
    ProbCompRuntime.evalDist, hrt,
    SPMFSemantics.ofHasEvalSPMF_evalDist]
  -- Now: evalDist X = evalDist Y (HasEvalSPMF form)
  change evalDist _ = evalDist _
  by_equiv
  rvcgen; subst_vars
  cases b
  · -- b = false
    rel_dist
    simp (config := { decide := true }) only [evalDist_bind,
      evalDist_pure, pure_bind, bind_assoc, ite_false]
    -- Peel shared encaps
    congr 1; funext x
    -- LHS: keygen >>= fun x₁ => decaps >>= $ᵗ K >>= simulateQ
    -- RHS: $ᵗ K >>= keygen >>= simulateQ
    -- Swap keygen past the rest on LHS, drop dead decaps
    rw [show ∀ (f : _ → _ → SPMF _),
      (evalDist kem.keygen >>= fun x₁ =>
        evalDist (kem.decaps b.2 x.1) >>= fun _ =>
          evalDist (runtime.liftProbComp ($ᵗ K)) >>=
            fun kRand => f x₁ kRand) =
      (evalDist (runtime.liftProbComp ($ᵗ K)) >>= fun kRand =>
        evalDist kem.keygen >>= fun x₁ => f x₁ kRand) from
          fun f => by
            -- First drop dead decaps under keygen binder
            have hdead : ∀ x₁,
              (evalDist (kem.decaps b.2 x.1) >>= fun _ =>
                evalDist (runtime.liftProbComp ($ᵗ K)) >>=
                  fun kRand => f x₁ kRand) =
              (evalDist (runtime.liftProbComp ($ᵗ K)) >>=
                fun kRand => f x₁ kRand) :=
              fun x₁ => SPMF.evalDist_bind_const_eq _ _
            simp_rw [hdead]
            -- Now swap keygen past $ᵗ K
            exact SPMF.bind_bind_swap _ _ _]
    -- Now both: $ᵗ K >>= keygen >>= simulateQ.run(init)
    -- Only difference: initial state {b.1, b.2} vs {default, default}
    -- Both have isFirst = true, so initial inner state is dead.
    -- The simulateQ oracles differ in lastKey (some x.2 vs some kRand)
    -- but kRand IS x_1 on RHS... these should be the same variable.
    -- The simulateQ oracle uses kRand (bound in outer scope) for
    -- the first-query key. The lastKey in postState uses x.2 (LHS)
    -- vs x_1 (RHS) — but these are the SAME value (kRand = the
    -- $ᵗ K sample). The initial inner state still differs.
    -- Try eliminating with evalDist_bind_const_eq for remaining
    -- dead bindings, if any.
    sorry
  · -- b = true: same oracle, different dead initial state.
    -- After `simp_rw [SPMF.evalDist_bind_const_eq]` eliminates
    -- dead code, `evalDist_simulateQ_run_bind_fst_eq_of_impl_state_indep`
    -- closes this (the oracle impl is state-independent because
    -- isFirst=true ignores the inner CKA_GameState).
    sorry

/-- **Theorem 2** (Alwen–Coretti–Dodis, Section 4.1.2).

If KEM is IND-CPA-secure, then `kemCKA kem` is CKA-secure with the
same advantage:  `Adv^CKA(A) ≤ Adv^KEM_cpa(B)`. -/
theorem kemCKA_secure
    [spec.Fintype] [spec.Inhabited]
    (runtime : ProbCompRuntime (OracleComp spec))
    (hrt : runtime.toSPMFSemantics =
      SPMFSemantics.ofHasEvalSPMF (OracleComp spec))
    (adversary : (kemCKA kem).CKA_Adversary) :
    (kemCKA kem).CKA_Advantage runtime adversary ≤
      kem.IND_CPA_Advantage runtime
        (kemCKA_IND_CPA_reduction kem adversary) := by
  simp only [CKAScheme.CKA_Advantage, KEMScheme.IND_CPA_Advantage]
  rw [kemCKA_game_eq_kem_game kem runtime hrt]

end Theorem2
