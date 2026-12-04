import UV.DetectedMarkCost
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Positive-order numerator marks at collapsing rank-one depth. The rescaled
integrand is dominated on the positive ray by the Gamma integrand for every
positive depth. -/

noncomputable section
open MeasureTheory Set Filter Real Asymptotics
open scoped Topology

namespace UV.DetectedMark

private def rescaled (n : ℕ) (τ y : ℝ) : ℝ :=
  y ^ (n + 1) * exp (-y ^ 2) / √(τ + y ^ 2)

private theorem rescale_cost (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (((n : ℝ) + 1) / 2) * cost (n + 1) τ =
      2 * π ^ 2 * ∫ y : ℝ in Ioi 0, rescaled n τ y := by
  let a := √τ
  have ha : 0 < a := Real.sqrt_pos.mpr hτ
  have ha2 : a ^ 2 = τ := Real.sq_sqrt hτ.le
  have hp : τ ^ (((n : ℝ) + 1) / 2) = a ^ (n + 1) := by
    dsimp [a]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, Nat.cast_add_one]
    congr 1
    ring
  have hs := integral_comp_mul_left_Ioi (rescaled n τ) 0 ha
  simp only [mul_zero, smul_eq_mul] at hs
  have he (x : ℝ) : rescaled n τ (a * x) =
      a ^ n * (x ^ (n + 1) * exp (-τ * x ^ 2) / √(1 + x ^ 2)) := by
    unfold rescaled
    rw [show τ + (a * x) ^ 2 = a ^ 2 * (1 + x ^ 2) by rw [← ha2]; ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
      show -(a * x) ^ 2 = -τ * x ^ 2 by rw [← ha2]; ring,
      mul_pow, pow_succ a]
    field_simp
  simp_rw [he] at hs
  rw [integral_const_mul] at hs
  rw [hp, cost_eq_ray _ hτ, pow_succ]
  have h := congrArg (a * ·) hs
  dsimp only at h
  rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul] at h
  linear_combination 2 * π ^ 2 * h

private theorem gaussian_bound (n : ℕ) {τ y : ℝ} (ht : 0 < τ) (hy : 0 < y) :
    ‖rescaled n τ y‖ ≤ y ^ n * exp (-y ^ 2) := by
  have hroot : y ≤ √(τ + y ^ 2) := by
    rw [Real.le_sqrt hy.le (by positivity)]
    linarith
  simp only [rescaled, Real.norm_of_nonneg (by positivity :
    0 ≤ y ^ (n + 1) * exp (-y ^ 2) / √(τ + y ^ 2))]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ y ^ n * exp (-y ^ 2) by positivity)]

private theorem gaussian_majorant_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ n * exp (-y ^ 2)) (Ioi 0) := by
  have hn : -1 < (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  simpa only [Real.rpow_natCast, neg_one_mul] using
    integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one hn

private theorem rescaled_gamma_limit (n : ℕ) :
    Tendsto (fun τ : ℝ => ∫ y : ℝ in Ioi 0, rescaled n τ y) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * Gamma (((n : ℝ) + 1) / 2))) := by
  let g := fun y : ℝ => y ^ n * exp (-y ^ 2)
  have hn : -1 < (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hi : IntegrableOn g (Ioi 0) := gaussian_majorant_integrable n
  have hg : (∫ y : ℝ in Ioi 0, g y) = (1 / 2 : ℝ) * Gamma (((n : ℝ) + 1) / 2) := by
    simpa only [g, Real.rpow_two, Real.rpow_natCast, neg_one_mul, Real.one_rpow, one_mul] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (b := 1) (by norm_num) hn zero_lt_one
  rw [← hg]
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi ?_
  · exact Eventually.of_forall fun τ => (by unfold rescaled; fun_prop :
      Measurable (rescaled n τ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact gaussian_bound n hτ hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hs : Tendsto (fun τ : ℝ => √(τ + y ^ 2)) (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous (fun τ : ℝ => √(τ + y ^ 2)) := by fun_prop
      simpa only [zero_add, Real.sqrt_sq hy'.le] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have he : y ^ (n + 1) * exp (-y ^ 2) / y = g y := by
      dsimp [g]
      rw [pow_succ]
      field_simp
    rw [← he]
    exact tendsto_const_nhds.div hs hy'.ne'

/-- The exact positive-order coefficient for the full four-dimensional cost. -/
theorem positive_order_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (fun τ : ℝ => τ ^ ((m : ℝ) / 2) * cost m τ) (𝓝[>] 0)
      (𝓝 (π ^ 2 * Gamma ((m : ℝ) / 2))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.cast_add_one]
  have h := (rescaled_gamma_limit n).const_mul (2 * π ^ 2)
  have he : 2 * π ^ 2 * (1 / 2 * Gamma (((n : ℝ) + 1) / 2)) =
      π ^ 2 * Gamma (((n : ℝ) + 1) / 2) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ using (rescale_cost n hτ).symm

/-- The positive-m clause of eq:uvpeN-mark-threshold, with ratio tending to one. -/
theorem positive_order_equivalent (m : ℕ) (hm : 0 < m) :
    cost m ~[𝓝[>] (0 : ℝ)] (fun τ : ℝ => π ^ 2 * Gamma ((m : ℝ) / 2) *
      τ ^ (-((m : ℝ) / 2))) := by
  have hc : 0 < π ^ 2 * Gamma ((m : ℝ) / 2) :=
    mul_pos (sq_pos_of_pos Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity))
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have h := (positive_order_limit m hm).div_const (π ^ 2 * Gamma ((m : ℝ) / 2))
    rw [div_self hc.ne'] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have ht : 0 < τ := hτ
    dsimp only [Pi.div_apply]
    rw [Real.rpow_neg ht.le]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have ht : 0 < τ := hτ
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos ht _).ne'

/-- Uniform two-sided bounds for the normalized marked cost on (0,1]. The
lower constant is the strictly positive integral at unit depth. -/
theorem positive_order_uniform (m : ℕ) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      c ≤ τ ^ ((m : ℝ) / 2) * cost m τ ∧ τ ^ ((m : ℝ) / 2) * cost m τ ≤ C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let g := fun y : ℝ => y ^ n * exp (-y ^ 2)
  have hg : IntegrableOn g (Ioi 0) := gaussian_majorant_integrable n
  have hi {τ : ℝ} (ht : 0 < τ) : IntegrableOn (rescaled n τ) (Ioi 0) := by
    apply hg.mono' (by unfold rescaled; fun_prop : Measurable (rescaled n τ)).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => gaussian_bound n ht hy
  have hpos {y : ℝ} (hy : 0 < y) : 0 < rescaled n 1 y := by unfold rescaled; positivity
  have hn := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono
    fun y hy => (hpos hy).le
  have hunit : 0 < ∫ y : ℝ in Ioi 0, rescaled n 1 y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn (hi zero_lt_one)).mpr
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (rescaled n 1) := fun y hy => (hpos hy).ne'
    rw [inter_eq_right.mpr hsub]
    simp
  refine ⟨2 * π ^ 2 * ∫ y : ℝ in Ioi 0, rescaled n 1 y,
    2 * π ^ 2 * ∫ y : ℝ in Ioi 0, g y, by positivity, ?_⟩
  intro τ ht h1
  rw [Nat.cast_add_one, rescale_cost n ht]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (hi zero_lt_one) (hi ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    exact div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < √(τ + y ^ 2))
      (Real.sqrt_le_sqrt (add_le_add_right h1 _))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (hi ht) hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (le_abs_self _).trans (gaussian_bound n ht hy)

end UV.DetectedMark
