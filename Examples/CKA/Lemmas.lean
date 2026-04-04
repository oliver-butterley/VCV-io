/-
Copyright (c) 2026 Oliver Butterley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Butterley
-/
import VCVio.OracleComp.EvalDist
import VCVio.ProgramLogic.Relational.SimulateQ

/-!
# Helper Lemmas for CKA Security Proofs

Two reusable lemmas needed for the CKA-from-KEM reduction proof.

- `evalDist_bind_const_of_neverFail` — dead-code elimination.
- `evalDist_simulateQ_run_fst_eq_of_impl_state_indep` — initial
  state irrelevance for `simulateQ`.
-/

open OracleSpec OracleComp ENNReal

variable {ι : Type} {spec : OracleSpec ι}
  [spec.Fintype] [spec.Inhabited]

/-! ## Dead-Code Elimination -/

/-- Binding a computation and discarding its result preserves the
distribution when the discarded computation never fails. For
`OracleComp spec` this is always the case. -/
lemma evalDist_bind_const
    {α β : Type} (mx : OracleComp spec α)
    (my : OracleComp spec β) :
    evalDist (mx >>= fun _ => my) = evalDist my := by
  apply evalDist_ext; intro y
  simp [probOutput_bind_const]

/-! ## Initial-State Irrelevance for `simulateQ` -/

/-- If an oracle implementation produces the same `(output, state)`
distribution regardless of the input state, then the initial state
of `simulateQ` doesn't affect the output distribution.

This follows from `relTriple_simulateQ_run` with the trivial state
relation `fun _ _ => True`. -/
lemma evalDist_simulateQ_run_fst_eq_of_impl_state_indep
    {α σ : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec)))
    (comp : OracleComp spec α)
    (h : ∀ (t : spec.Domain) (s₁ s₂ : σ),
      evalDist ((impl t).run s₁) =
        evalDist ((impl t).run s₂))
    (s₁ s₂ : σ) :
    evalDist (Prod.fst <$> (simulateQ impl comp).run s₁) =
      evalDist (Prod.fst <$> (simulateQ impl comp).run s₂) := by
  open OracleComp.ProgramLogic.Relational in
  have hrel := relTriple_simulateQ_run impl impl
    (fun (_ : σ) (_ : σ) => True) comp
    (fun t s₁ s₂ _ =>
      relTriple_of_evalDist_eq (h t s₁ s₂)
        (fun _ => ⟨rfl, trivial⟩))
    s₁ s₂ trivial
  have hfst : RelTriple
      (Prod.fst <$> (simulateQ impl comp).run s₁)
      (Prod.fst <$> (simulateQ impl comp).run s₂)
      (EqRel α) :=
    relTriple_map (relTriple_post_mono hrel
      (fun _ _ hp => hp.1))
  exact evalDist_eq_of_relTriple_eqRel hfst

/-- Corollary: composing `simulateQ.run` with any function of the
output (ignoring the final state) preserves the initial-state
irrelevance property. -/
lemma evalDist_simulateQ_run_bind_fst_eq_of_impl_state_indep
    {α β σ : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec)))
    (comp : OracleComp spec α)
    (f : α → SPMF β)
    (h : ∀ (t : spec.Domain) (s₁ s₂ : σ),
      evalDist ((impl t).run s₁) =
        evalDist ((impl t).run s₂))
    (s₁ s₂ : σ) :
    (evalDist ((simulateQ impl comp).run s₁) >>=
      fun r => f r.1) =
    (evalDist ((simulateQ impl comp).run s₂) >>=
      fun r => f r.1) := by
  open OracleComp.ProgramLogic.Relational in
  have hrel := relTriple_simulateQ_run impl impl
    (fun (_ : σ) (_ : σ) => True) comp
    (fun t s₁ s₂ _ =>
      relTriple_of_evalDist_eq (h t s₁ s₂)
        (fun _ => ⟨rfl, trivial⟩))
    s₁ s₂ trivial
  -- hrel : RelTriple (.run s₁) (.run s₂) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ True)
  -- Extract: for all z, Pr[= z | .run s₁ >>= fun r => f r.1]
  --        = Pr[= z | .run s₂ >>= fun r => f r.1]
  -- Use the Fst projection equality from the existing lemma.
  have heq := evalDist_simulateQ_run_fst_eq_of_impl_state_indep
    impl comp h s₁ s₂
  -- heq : evalDist (Prod.fst <$> .run s₁) = ... s₂
  -- The goal is: (evalDist (.run s₁) >>= fun r => f r.1)
  --            = (evalDist (.run s₂) >>= fun r => f r.1)
  -- Key: (m >>= fun r => f r.1) = (Prod.fst <$> m) >>= f
  -- This is bind_map associativity.
  have lhs_eq : (evalDist ((simulateQ impl comp).run s₁) >>=
      fun r => f r.1) =
      (evalDist (Prod.fst <$> (simulateQ impl comp).run s₁) >>= f) := by
    simp [map_eq_bind_pure_comp, bind_assoc, pure_bind,
      evalDist_bind, evalDist_pure, evalDist_map]
  have rhs_eq : (evalDist ((simulateQ impl comp).run s₂) >>=
      fun r => f r.1) =
      (evalDist (Prod.fst <$> (simulateQ impl comp).run s₂) >>= f) := by
    simp [map_eq_bind_pure_comp, bind_assoc, pure_bind,
      evalDist_bind, evalDist_pure, evalDist_map]
  rw [lhs_eq, rhs_eq, heq]

/-! ## SPMF-Level Bind Lemmas -/

/-- Dead-code elimination at the SPMF level: binding an SPMF that
never fails and discarding its result is the identity. -/
lemma SPMF.bind_const_of_toPMF_none_eq_zero
    {α β : Type} (p : SPMF α) (q : SPMF β)
    (hp : p.toPMF none = 0) :
    (p >>= fun _ => q) = q := by
  ext y
  simp only [SPMF.bind_apply_eq_tsum]
  rw [ENNReal.tsum_mul_right]
  have h1 := SPMF.tsum_toPMF_some_add_toPMF_none p
  rw [hp, add_zero] at h1
  have h2 : ∑' (i : α), p i = 1 := h1
  rw [h2, one_mul]

/-- Dead-code elimination for `evalDist` at the SPMF level.
Since `OracleComp spec` never fails, `evalDist mx` never fails. -/
lemma SPMF.evalDist_bind_const_eq
    {α β : Type} (mx : OracleComp spec α)
    (f : SPMF β) :
    (evalDist mx >>= fun _ => f) = f := by
  apply SPMF.bind_const_of_toPMF_none_eq_zero
  have : Pr[⊥ | mx] = 0 := probFailure_eq_zero
  exact this

/-- Swapping two independent SPMF draws preserves the distribution.
Analogous to `probOutput_bind_bind_swap`. -/
lemma SPMF.bind_bind_swap
    {α β γ : Type} (p : SPMF α) (q : SPMF β)
    (f : α → β → SPMF γ) :
    (p >>= fun a => q >>= fun b => f a b) =
      (q >>= fun b => p >>= fun a => f a b) := by
  ext z
  simp only [SPMF.bind_apply_eq_tsum]
  -- LHS: ∑ a, p(a) * (∑ b, q(b) * f(a,b)(z))
  -- RHS: ∑ b, q(b) * (∑ a, p(a) * f(a,b)(z))
  -- Distribute multiplication into the inner tsum
  simp_rw [← ENNReal.tsum_mul_left]
  -- Now: ∑ a, ∑ b, p(a) * (q(b) * f(a,b)(z))
  --    = ∑ b, ∑ a, q(b) * (p(a) * f(a,b)(z))
  rw [ENNReal.tsum_comm]
  congr 1; ext b; congr 1; ext a; ring
