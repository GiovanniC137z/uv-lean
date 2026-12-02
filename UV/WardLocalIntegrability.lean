import UV.WardCommonCutoff
import UV.GlobalConvergence

/-! Local integrability of the canonical massless Ward terms. The
singular origin is kept as a null set; no positive mass is introduced. -/
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped BigOperators Topology

namespace UV

theorem nonnegative_laplace_le_total_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {u : ℝ} (hu : 0 ≤ u) :
    laplace ρ u ≤ ρ.real univ := by
  have h := nonnegative_laplace_antitone ρ hp (le_refl 0) hu
  simpa [laplace] using h

theorem wardLaplaceKernel_mass_bounds (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a u : ℝ) :
    0 ≤ wardLaplaceKernel ρ a u ∧ wardLaplaceKernel ρ a u ≤ ρ.real univ := by
  constructor
  · exact integral_nonneg fun _ => exp_nonneg _
  · exact nonnegative_laplace_le_total_mass ρ hp (mul_nonneg (sq_nonneg a) (le_max_right _ _))

theorem bareWardLine_trace_measurable (m : ℝ) (ν : Fin 4) :
    Measurable (fun k : DiracMomentum => Matrix.trace (bareWardLine m k ν)) := by
  simp_rw [bareWardLine_trace]
  fun_prop

theorem bareWardCutoffTerm_measurable {F : ℝ → ℝ} (hF : Measurable F)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    Measurable (bareWardCutoffTerm F m Q ν) := by
  unfold bareWardCutoffTerm
  apply Measurable.mul
  · apply Complex.measurable_ofReal.comp
    exact (hF.comp (by fun_prop)).mul (hF.comp (by fun_prop))
  · exact bareWardLine_trace_measurable m ν

theorem bareWardRemainder_measurable {F : ℝ → ℝ} (hF : Measurable F)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) :
    Measurable (bareWardRemainder F m Q ν) := by
  unfold bareWardRemainder
  apply Measurable.mul
  · apply Complex.measurable_ofReal.comp
    exact (hF.comp (by fun_prop)).mul ((hF.comp (by fun_prop)).sub (hF.comp (by fun_prop)))
  · exact bareWardLine_trace_measurable m ν

/-- The genuine 1/|k| singularity is integrable on every compact centered
ball in four dimensions, derived from an actual radial Gaussian moment. -/
theorem inverse_norm_integrableOn_closedBall (R : ℝ) :
    IntegrableOn (fun k : DiracMomentum => ‖k‖⁻¹) (closedBall 0 R) := by
  have hg : Integrable (fun k : DiracMomentum => ‖k‖⁻¹ * exp (-‖k‖ ^ 2)) := by
    simpa only [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, neg_one_mul]
      using massless_gaussian_integrable (d := 1) (b := 1) (by norm_num) (by norm_num)
  apply (hg.const_mul (exp (R ^ 2))).integrableOn.mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with k hk
  have hkR : ‖k‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hk
  have hR : 0 ≤ R := (norm_nonneg k).trans hkR
  have hs : ‖k‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg k) hR).mpr hkR
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
  calc
    _ = exp (‖k‖ ^ 2) * (‖k‖⁻¹ * exp (-‖k‖ ^ 2)) := by rw [Real.exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (by positivity)

theorem bareWardCutoffTerm_norm_le_inverse_norm
    {F : ℝ → ℝ} {M : ℝ} (hF : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q k : DiracMomentum) (ν : Fin 4) (hk : 0 < ‖k‖) :
    ‖bareWardCutoffTerm F m Q ν k‖ ≤ (4 * M ^ 2) * ‖k‖⁻¹ := by
  have hM : 0 ≤ M := (hF 0).1.trans (hF 0).2
  unfold bareWardCutoffTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hF _).1, abs_of_nonneg (hF _).1]
  calc
    _ ≤ M ^ 2 * (4 / ‖k‖) := by
      apply mul_le_mul
      · simpa only [pow_two] using mul_le_mul (hF _).2 (hF _).2 (hF _).1 hM
      · exact bareWardLine_trace_norm_bound m k ν hk
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

theorem bareWardRemainder_norm_le_inverse_norm
    {F : ℝ → ℝ} {M : ℝ} (hF : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q k : DiracMomentum) (ν : Fin 4) (hk : 0 < ‖k‖) :
    ‖bareWardRemainder F m Q ν k‖ ≤ (8 * M ^ 2) * ‖k‖⁻¹ := by
  have hM : 0 ≤ M := (hF 0).1.trans (hF 0).2
  have hd : |F (‖k + Q‖ ^ 2) - F (‖k - Q‖ ^ 2)| ≤ 2 * M := by
    calc
      _ ≤ |F (‖k + Q‖ ^ 2)| + |F (‖k - Q‖ ^ 2)| := abs_sub _ _
      _ = F (‖k + Q‖ ^ 2) + F (‖k - Q‖ ^ 2) := by
        rw [abs_of_nonneg (hF _).1, abs_of_nonneg (hF _).1]
      _ ≤ _ := by linarith [(hF (‖k + Q‖ ^ 2)).2, (hF (‖k - Q‖ ^ 2)).2]
  unfold bareWardRemainder
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF _).1]
  calc
    _ ≤ (M * (2 * M)) * (4 / ‖k‖) := by
      apply mul_le_mul
      · exact mul_le_mul (hF _).2 hd (abs_nonneg _) hM
      · exact bareWardLine_trace_norm_bound m k ν hk
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

theorem bareWardCutoffTerm_integrableOn_closedBall
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    IntegrableOn (bareWardCutoffTerm F m Q ν) (closedBall 0 R) := by
  apply ((inverse_norm_integrableOn_closedBall R).const_mul (4 * M ^ 2)).mono'
    (bareWardCutoffTerm_measurable hF m Q ν).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0 : DiracMomentum)).ae_notMem volume)] with k hk
  exact bareWardCutoffTerm_norm_le_inverse_norm hFM m Q k ν
    (norm_pos_iff.mpr (by simpa only [mem_singleton_iff] using hk))

theorem bareWardRemainder_integrableOn_closedBall
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    IntegrableOn (bareWardRemainder F m Q ν) (closedBall 0 R) := by
  apply ((inverse_norm_integrableOn_closedBall R).const_mul (8 * M ^ 2)).mono'
    (bareWardRemainder_measurable hF m Q ν).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0 : DiracMomentum)).ae_notMem volume)] with k hk
  exact bareWardRemainder_norm_le_inverse_norm hFM m Q k ν
    (norm_pos_iff.mpr (by simpa only [mem_singleton_iff] using hk))

end UV
