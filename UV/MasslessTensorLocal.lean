import UV.GeneralQED
import UV.WardLocalIntegrability

/-! The literal two-pole local envelope for the canonical tensor, and
its local L1 integrability in four dimensions, including coincident poles. -/
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology BigOperators

namespace UV

theorem inverse_norm_gaussian_memLp_two :
    MemLp (fun k : DiracMomentum => ‖k‖⁻¹ * exp (-‖k‖ ^ 2)) 2 := by
  have hm : AEStronglyMeasurable (fun k : DiracMomentum => ‖k‖⁻¹ * exp (-‖k‖ ^ 2)) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := massless_gaussian_integrable (d := 0) (b := 2) (by norm_num) (by norm_num)
  apply hi.congr
  filter_upwards with k
  simp only [zero_sub, norm_mul, norm_inv, Real.norm_of_nonneg (norm_nonneg k),
    Real.norm_of_nonneg (exp_nonneg _), mul_pow]
  rw [Real.rpow_neg (norm_nonneg k), Real.rpow_two, inv_pow, ← Real.exp_nat_mul]
  congr 1
  congr 1
  ring

theorem two_inverse_norms_integrableOn_closedBall (Q : DiracMomentum) (R : ℝ) :
    IntegrableOn (fun k : DiracMomentum => 1 / (‖k‖ * ‖k + Q‖)) (closedBall 0 R) := by
  let f : DiracMomentum → ℝ := fun k => ‖k‖⁻¹ * exp (-‖k‖ ^ 2)
  have hi := inverse_norm_gaussian_memLp_two.integrable_mul
    (inverse_norm_gaussian_memLp_two.comp_measurePreserving (measurePreserving_add_right volume Q))
  apply (hi.const_mul (exp (R ^ 2 + (R + ‖Q‖) ^ 2))).integrableOn.mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with k hk
  have hkR : ‖k‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hk
  have hR : 0 ≤ R := (norm_nonneg k).trans hkR
  have hkQ : ‖k + Q‖ ≤ R + ‖Q‖ := (norm_add_le _ _).trans (add_le_add_right hkR _)
  have hsq1 := (sq_le_sq₀ (norm_nonneg k) hR).mpr hkR
  have hsq2 := (sq_le_sq₀ (norm_nonneg (k + Q)) (by positivity)).mpr hkQ
  have he : 1 / (‖k‖ * ‖k + Q‖) =
      exp (‖k‖ ^ 2 + ‖k + Q‖ ^ 2) * (f k * f (k + Q)) := by
    dsimp only [f]
    rw [one_div, mul_inv]
    symm
    calc
      _ = (‖k‖⁻¹ * ‖k + Q‖⁻¹) *
        (exp (‖k‖ ^ 2) * exp (-‖k‖ ^ 2)) *
        (exp (‖k + Q‖ ^ 2) * exp (-‖k + Q‖ ^ 2)) := by rw [exp_add]; ring
      _ = _ := by simp only [← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [Real.norm_of_nonneg (by positivity), he]
  apply mul_le_mul_of_nonneg_right _ (by dsimp only [f]; positivity)
  exact exp_le_exp.mpr (by linarith)

theorem dressedBareWardEntry_inverse_norm_bound
    {F : ℝ → ℝ} {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (μ i j : Fin 4) {k : DiracMomentum} (hk : k ≠ 0) :
    ‖dressedBareWardEntry F m μ i j k‖ ≤ M / ‖k‖ := by
  have hM : 0 ≤ M := (hFM 0).1.trans (hFM 0).2
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hM hkn.le)).mp
  rw [div_pow]
  apply (dressedBareWardEntry_sq_bound F m μ i j k hk).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hFM _).1 (hFM _).2 2) (sq_nonneg _)

theorem bareWardTensor_two_pole_bound
    {F : ℝ → ℝ} {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (μ ν : Fin 4) {k : DiracMomentum}
    (hk : k ≠ 0) (hkQ : k + Q ≠ 0) :
    ‖bareWardTensor F m Q μ ν k‖ ≤ 16 * M ^ 2 / (‖k‖ * ‖k + Q‖) := by
  have hM : 0 ≤ M := (hFM 0).1.trans (hFM 0).2
  rw [bareWardTensor_eq_entries]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (M / ‖k‖) * (M / ‖k + Q‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (dressedBareWardEntry_inverse_norm_bound hFM m μ i j hk)
        (dressedBareWardEntry_inverse_norm_bound hFM m ν j i hkQ) (norm_nonneg _)
        (div_nonneg hM (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem bareWardTensor_integrableOn_closedBall
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (μ ν : Fin 4) (R : ℝ) :
    IntegrableOn (bareWardTensor F m Q μ ν) (closedBall 0 R) := by
  apply ((two_inverse_norms_integrableOn_closedBall Q R).const_mul (16 * M ^ 2)).mono'
  · apply Measurable.aestronglyMeasurable
    have he : bareWardTensor F m Q μ ν = fun k =>
        ∑ i, ∑ j, dressedBareWardEntry F m μ i j k * dressedBareWardEntry F m ν j i (k + Q) :=
      funext fun k => bareWardTensor_eq_entries F m Q k μ ν
    rw [he]
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact (dressedBareWardEntry_measurable hF m μ i j).mul
      ((dressedBareWardEntry_measurable hF m ν j i).comp (by fun_prop))
  · filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0 : DiracMomentum)).ae_notMem volume),
      ae_restrict_of_ae ((Set.countable_singleton (-Q)).ae_notMem volume)] with k hk hkQ
    have hk0 : k ≠ 0 := by simpa only [mem_singleton_iff] using hk
    have hkQ0 : k + Q ≠ 0 := by
      intro hz
      exact hkQ (by simpa only [mem_singleton_iff] using eq_neg_of_add_eq_zero_left hz)
    convert bareWardTensor_two_pole_bound hFM m Q μ ν hk0 hkQ0 using 1
    ring

theorem bareWardTensor_massless_coincident_bound
    {F : ℝ → ℝ} {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (μ ν : Fin 4) {k : DiracMomentum} (hk : k ≠ 0) :
    ‖bareWardTensor F 0 0 μ ν k‖ ≤ 16 * M ^ 2 / ‖k‖ ^ 2 := by
  simpa only [add_zero, pow_two] using bareWardTensor_two_pole_bound hFM 0 0 μ ν hk (by simpa using hk)

end UV
