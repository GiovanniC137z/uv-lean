import UV.WardCommonCutoff

/-! Canonical Ward contraction with the massless poles excluded only on
their actual null sets. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Matrix

namespace UV

theorem freeDiracSymbol_mul_propagator_off_zero (m : ℝ) (k : DiracMomentum) (hk : k ≠ 0) :
    freeDiracSymbol m k * freeDiracPropagator m k = 1 := by
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hd : ((‖k‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (‖k‖ ^ 2 + m ^ 2 : ℝ) ≠ 0)
  unfold freeDiracPropagator
  rw [Matrix.mul_smul, freeDiracSymbol_mul_numerator, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem freeDiracPropagator_mul_symbol_off_zero (m : ℝ) (k : DiracMomentum) (hk : k ≠ 0) :
    freeDiracPropagator m k * freeDiracSymbol m k = 1 :=
  Matrix.mul_eq_one_comm.mp (freeDiracSymbol_mul_propagator_off_zero m k hk)

theorem bare_ward_trace_contraction_off_poles (m : ℝ) (Q k : DiracMomentum)
    (ν : Fin 4) (hk : k ≠ 0) (hkQ : k + Q ≠ 0) :
    (∑ μ, (Q μ : ℂ) * Matrix.trace (bareWardLine m k μ * bareWardLine m (k + Q) ν)) =
      Matrix.trace (bareWardLine m k ν) - Matrix.trace (bareWardLine m (k + Q) ν) := by
  have hsum : (∑ μ, (Q μ : ℂ) •
      (bareWardLine m k μ * bareWardLine m (k + Q) ν)) =
      (freeDiracSymbol m (k + Q) - freeDiracSymbol m k) * freeDiracPropagator m k *
        bareWardLine m (k + Q) ν := by
    simp only [bareWardLine, ← smul_mul_assoc, ← Finset.sum_mul]
    rw [bare_gamma_contraction, freeDiracSymbol_add_sub]
  have htrace : (∑ μ, (Q μ : ℂ) * Matrix.trace
      (bareWardLine m k μ * bareWardLine m (k + Q) ν)) =
      Matrix.trace (∑ μ, (Q μ : ℂ) •
        (bareWardLine m k μ * bareWardLine m (k + Q) ν)) := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul]
  rw [htrace, hsum, sub_mul, sub_mul, Matrix.trace_sub]
  congr 1
  · rw [Matrix.trace_mul_cycle (freeDiracSymbol m (k + Q))
      (freeDiracPropagator m k) (bareWardLine m (k + Q) ν)]
    unfold bareWardLine
    rw [Matrix.mul_assoc (Complex.I • euclideanGamma ν) (freeDiracPropagator m (k + Q))
      (freeDiracSymbol m (k + Q)), freeDiracPropagator_mul_symbol_off_zero m (k + Q) hkQ,
      Matrix.mul_one]
  · rw [freeDiracSymbol_mul_propagator_off_zero m k hk, Matrix.one_mul]

theorem bare_ward_tensor_contraction_off_poles (F : ℝ → ℝ) (m : ℝ)
    (Q k : DiracMomentum) (ν : Fin 4) (hk : k ≠ 0) (hkQ : k + Q ≠ 0) :
    (∑ μ, (Q μ : ℂ) * bareWardTensor F m Q μ ν k) = bareWardContracted F m Q ν k := by
  unfold bareWardTensor bareWardContracted
  rw [show (∑ μ, (Q μ : ℂ) *
      ((F (‖k‖ ^ 2) * F (‖k + Q‖ ^ 2) : ℝ) *
        Matrix.trace (bareWardLine m k μ * bareWardLine m (k + Q) ν))) =
      (F (‖k‖ ^ 2) * F (‖k + Q‖ ^ 2) : ℝ) *
        ∑ μ, (Q μ : ℂ) * Matrix.trace (bareWardLine m k μ * bareWardLine m (k + Q) ν) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    ring]
  rw [bare_ward_trace_contraction_off_poles m Q k ν hk hkQ]

theorem bare_ward_tensor_contraction_ae (F : ℝ → ℝ) (m : ℝ)
    (Q : DiracMomentum) (ν : Fin 4) :
    (fun k => ∑ μ, (Q μ : ℂ) * bareWardTensor F m Q μ ν k) =ᵐ[volume]
      bareWardContracted F m Q ν := by
  filter_upwards [(Set.countable_singleton (0 : DiracMomentum)).ae_notMem volume,
    (Set.countable_singleton (-Q)).ae_notMem volume] with k hk hkQ
  apply bare_ward_tensor_contraction_off_poles F m Q k ν
  · simpa only [mem_singleton_iff] using hk
  · intro he
    apply hkQ
    change k = -Q
    exact eq_neg_of_add_eq_zero_left he

theorem bare_ward_contracted_integrable_all_masses (F : ℝ → ℝ) (m : ℝ)
    (Q : DiracMomentum) (hH : ∀ μ ν, Integrable (bareWardTensor F m Q μ ν)) (ν : Fin 4) :
    Integrable (bareWardContracted F m Q ν) := by
  have hi := integrable_finset_sum Finset.univ (fun μ _ => (hH μ ν).const_mul (Q μ : ℂ))
  exact hi.congr (bare_ward_tensor_contraction_ae F m Q ν)

end UV
