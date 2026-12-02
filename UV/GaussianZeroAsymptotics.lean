import UV.GaussianZeroEvaluation
import UV.RadialEndpointExpansion
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Quantitative large-argument and logarithmic small-argument checks of
the exact zero-momentum Gaussian formula. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV

def gaussianZeroBracket (x : ℝ) : ℝ :=
  (1 + x) * Real.exp x * exponentialIntegral x - 1

theorem gaussianZeroBracket_integral {x : ℝ} (hx : 0 < x) :
    gaussianZeroBracket x =
      ∫ v : ℝ in Ioi 0, v * Real.exp (-v) / (v + x) ^ 2 := by
  simpa [gaussianZeroBracket] using
    (gaussian_radial_zero_integral (by norm_num : (0 : ℝ) < 1) hx).symm

theorem gaussianZeroBracket_large_enclosure {x : ℝ} (hx : 0 < x) :
    0 ≤ x⁻¹ ^ 2 - gaussianZeroBracket x ∧
      x⁻¹ ^ 2 - gaussianZeroBracket x ≤ 4 / x ^ 3 := by
  have h1 : IntegrableOn (fun v : ℝ => v * Real.exp (-v)) (Ioi 0) := by
    simpa using radial_exponential_nat_moment_integrable (by norm_num : (0 : ℝ) < 1) 1
  have h2 : IntegrableOn (fun v : ℝ => v ^ 2 * Real.exp (-v)) (Ioi 0) := by
    simpa using radial_exponential_nat_moment_integrable (by norm_num : (0 : ℝ) < 1) 2
  let f : ℝ → ℝ := fun v => v * Real.exp (-v) / (v + x) ^ 2
  let g : ℝ → ℝ := fun v => v * Real.exp (-v) / x ^ 2
  have hi : IntegrableOn f (Ioi 0) := by
    apply (h1.div_const (x ^ 2)).mono'
    · exact (by dsimp [f]; fun_prop : Measurable f).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' : 0 < v := hv
      dsimp [f]
      rw [abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
  have hg : IntegrableOn g (Ioi 0) := h1.div_const _
  have hpoint : ∀ᵐ v : ℝ ∂volume.restrict (Ioi 0),
      0 ≤ g v - f v ∧ g v - f v ≤ (2 / x ^ 3) * (v ^ 2 * Real.exp (-v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hden : 0 < v + x := by positivity
    have hrat : 0 ≤ x⁻¹ ^ 2 - (v + x)⁻¹ ^ 2 ∧
        x⁻¹ ^ 2 - (v + x)⁻¹ ^ 2 ≤ 2 * v / x ^ 3 := by
      constructor
      · apply sub_nonneg.mpr
        rw [inv_pow, inv_pow]
        apply (inv_le_inv₀ (by positivity) (by positivity)).2
        nlinarith
      · apply (le_div_iff₀ (pow_pos hx 3)).2
        field_simp [hx.ne', hden.ne']
        nlinarith [mul_nonneg (sq_nonneg v) hx.le, sq_nonneg v,
          mul_nonneg (sq_nonneg v) hv'.le]
    have hn : 0 ≤ v * Real.exp (-v) := by positivity
    constructor
    · have hh := mul_nonneg hn hrat.1
      dsimp [f, g]
      convert hh using 1
      simp only [div_eq_mul_inv, inv_pow]
      ring
    · have hh := mul_le_mul_of_nonneg_left hrat.2 hn
      dsimp [f, g]
      convert hh using 1 <;> simp only [div_eq_mul_inv, inv_pow] <;> ring
  have hgn : (∫ v : ℝ in Ioi 0, g v) = x⁻¹ ^ 2 := by
    rw [show g = (fun v : ℝ => (v ^ 1 * Real.exp (-(1 * v))) / x ^ 2) from by
      funext v; simp [g], integral_div,
      radial_exponential_nat_moment (by norm_num : (0 : ℝ) < 1) 1]
    norm_num
  have hUn : (∫ v : ℝ in Ioi 0, (2 / x ^ 3) * (v ^ 2 * Real.exp (-v))) = 4 / x ^ 3 := by
    rw [integral_const_mul]
    have hm := radial_exponential_nat_moment (by norm_num : (0 : ℝ) < 1) 2
    norm_num at hm
    rw [hm]
    ring
  have hlow := integral_nonneg_of_ae (hpoint.mono fun _ h => h.1)
  have hhigh := integral_mono_ae (hg.sub hi) (h2.const_mul (2 / x ^ 3))
    (hpoint.mono fun _ h => h.2)
  simp only [Pi.sub_apply] at hhigh
  rw [integral_sub hg hi, hgn] at hlow hhigh
  dsimp only [f] at hlow hhigh
  rw [← gaussianZeroBracket_integral hx] at hlow hhigh
  rw [hUn] at hhigh
  exact ⟨hlow, hhigh⟩

theorem exponentialIntegral_logarithmic_ratio :
    Tendsto (fun x : ℝ => exponentialIntegral x / (-Real.log x))
      (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrem : Tendsto (fun x : ℝ => exponentialIntegral x +
      Real.eulerMascheroniConstant + Real.log x) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact exponentialIntegral_error_bound hx
  have hsum : Tendsto (fun x : ℝ => exponentialIntegral x + Real.log x)
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
    convert hrem.sub_const Real.eulerMascheroniConstant using 1 <;> ring
  have hratio := hsum.div_atBot Real.tendsto_log_nhdsGT_zero
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have hn : (1 : ℝ) - 0 = 1 := by ring
  rw [hn] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx hx1
  have hl : Real.log x ≠ 0 := (Real.log_neg hx hx1).ne
  field_simp
  ring

/-- Logarithmic divergence with the exact leading coefficient one. -/
theorem gaussianZeroBracket_small_ratio :
    Tendsto (fun x : ℝ => gaussianZeroBracket x / (-Real.log x))
      (𝓝[>] 0) (𝓝 1) := by
  have hA : Tendsto (fun x : ℝ => (1 + x) * Real.exp x) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ => (1 + x) * Real.exp x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hunit := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_div_atTop (1 : ℝ)
  have h := (hA.mul exponentialIntegral_logarithmic_ratio).sub hunit
  norm_num only [mul_one, sub_zero] at h
  convert h using 1
  funext x
  dsimp [gaussianZeroBracket]
  ring

end UV
