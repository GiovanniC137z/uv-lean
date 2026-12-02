import UV.ExponentialIntegral
import UV.Holomorphy
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The principal complex exponential integral is defined by its actual
logarithmic finite part. The finite correction is an entire parameter integral. -/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology ComplexConjugate

namespace UV

def complexEinIntegrand (z : ℂ) (v : ℝ) : ℂ :=
  (1 - Complex.exp (-(v : ℂ) * z)) / (v : ℂ)

def complexEin (z : ℂ) : ℂ := ∫ v in Ioo (0 : ℝ) 1, complexEinIntegrand z v

def complexExponentialIntegral (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) - Complex.log z + complexEin z

theorem complexEinIntegrand_bound (z : ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ‖complexEinIntegrand z v‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hdiff := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(v : ℂ) * z) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at hdiff
  rw [norm_sub_rev] at hdiff
  have hn : ‖-(v : ℂ) * z‖ = v * ‖z‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
  rw [hn] at hdiff
  have he : Real.exp (v * ‖z‖) ≤ Real.exp ‖z‖ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _) hv.2.le)
  unfold complexEinIntegrand
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
  calc
    _ ≤ (v * ‖z‖ * Real.exp (v * ‖z‖)) / v :=
      div_le_div_of_nonneg_right hdiff hv.1.le
    _ ≤ (v * ‖z‖ * Real.exp ‖z‖) / v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hv.1.le (norm_nonneg z))) hv.1.le
    _ = _ := by field_simp [hv.1.ne']

theorem complexEinIntegrand_measurable (z : ℂ) : Measurable (complexEinIntegrand z) := by
  unfold complexEinIntegrand
  fun_prop

theorem complexEinIntegrand_integrable (z : ℂ) :
    IntegrableOn (complexEinIntegrand z) (Ioo (0 : ℝ) 1) := by
  apply (integrable_const (‖z‖ * Real.exp ‖z‖)).mono'
    (complexEinIntegrand_measurable z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact complexEinIntegrand_bound z hv

theorem complexEin_entire : Differentiable ℂ complexEin := by
  apply differentiableOn_univ.mp
  apply holomorphy_from_local_graph_majorants isOpen_univ
    (fun z _ => (complexEinIntegrand_measurable z).aestronglyMeasurable)
  · exact Eventually.of_forall (fun v => by unfold complexEinIntegrand; fun_prop)
  · intro c _
    refine ⟨1, zero_lt_one, subset_univ _, fun _ => (‖c‖ + 1) * Real.exp (‖c‖ + 1),
      integrable_const _, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    intro z hz
    have hz' : ‖z‖ ≤ ‖c‖ + 1 := by
      have hd : ‖z - c‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have hn := norm_add_le (z - c) c
      rw [sub_add_cancel] at hn
      linarith
    exact (complexEinIntegrand_bound z hv).trans
      (mul_le_mul hz' (Real.exp_le_exp.mpr hz') (Real.exp_nonneg _) (by positivity))

theorem complexExponentialIntegral_holomorphic :
    AnalyticOnNhd ℂ complexExponentialIntegral Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  exact ((differentiableAt_const (c := -(Real.eulerMascheroniConstant : ℂ))).sub
    (Complex.differentiableAt_log hz)).differentiableWithinAt.add
      (complexEin_entire z).differentiableWithinAt

theorem complexEin_real (s : ℝ) :
    complexEin (s : ℂ) =
      ((∫ v in Ioo (0 : ℝ) 1, (1 - Real.exp (-v * s)) / v : ℝ) : ℂ) := by
  unfold complexEin
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    simp only [complexEinIntegrand, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg])

theorem complexEin_real_scaled {s : ℝ} (hs : 0 < s) :
    complexEin (s : ℂ) = ((∫ v in (0 : ℝ)..s, exponentialIntegralRemainder v : ℝ) : ℂ) := by
  rw [complexEin_real]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := exponentialIntegralRemainder) (a := (0 : ℝ)) (b := (1 : ℝ)) s
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  unfold exponentialIntegralRemainder
  dsimp only
  have he : -(s * v) = -v * s := by ring
  rw [he]
  field_simp [hs.ne']

theorem complexExponentialIntegral_real {s : ℝ} (hs : 0 < s) :
    complexExponentialIntegral (s : ℂ) = (exponentialIntegral s : ℂ) := by
  unfold complexExponentialIntegral
  rw [← Complex.ofReal_log hs.le, complexEin_real_scaled hs,
    ← exponentialIntegral_exact_remainder hs]
  push_cast
  ring

theorem complexEin_conj (z : ℂ) : complexEin (conj z) = conj (complexEin z) := by
  unfold complexEin
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    simp [complexEinIntegrand, ← Complex.exp_conj])

theorem complexExponentialIntegral_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexExponentialIntegral (conj z) = conj (complexExponentialIntegral z) := by
  unfold complexExponentialIntegral
  rw [Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hz), complexEin_conj]
  simp only [map_add, map_sub, map_neg, Complex.conj_ofReal]

end UV
