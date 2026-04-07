import VCVio.OracleComp.EvalDist
import VCVio.ProgramLogic.Relational.SimulateQ

/-!
# Helper Lemmas for CKA Security Proofs

SimulateQ-specific lemmas for initial-state irrelevance, needed for the
CKA-from-KEM reduction proof.

The general `evalDist_bind_congr`, `evalDist_bind_bind_swap`, and
`evalDist_bind_const` lemmas are now in `VCVio.EvalDist.Monad.Basic`.
The SPMF-level `SPMF.bind_const_of_toPMF_none_eq_zero` and
`SPMF.bind_bind_swap` are in `ToMathlib.ProbabilityTheory.SPMF`.
-/

open OracleSpec OracleComp ENNReal

variable {ι : Type} {spec : OracleSpec ι}
  [spec.Fintype] [spec.Inhabited]

/-- If an oracle implementation produces the same `(output, state)`
distribution regardless of the input state, then the initial state
of `simulateQ` doesn't affect the output distribution. -/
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
  have heq := evalDist_simulateQ_run_fst_eq_of_impl_state_indep
    impl comp h s₁ s₂
  have lhs_eq : (evalDist ((simulateQ impl comp).run s₁) >>=
      fun r => f r.1) =
      (evalDist (Prod.fst <$> (simulateQ impl comp).run s₁)
        >>= f) := by
    simp [map_eq_bind_pure_comp, bind_assoc, pure_bind,
      evalDist_bind, evalDist_pure]
  have rhs_eq : (evalDist ((simulateQ impl comp).run s₂) >>=
      fun r => f r.1) =
      (evalDist (Prod.fst <$> (simulateQ impl comp).run s₂)
        >>= f) := by
    simp [map_eq_bind_pure_comp, bind_assoc, pure_bind,
      evalDist_bind, evalDist_pure]
  rw [lhs_eq, rhs_eq, heq]
