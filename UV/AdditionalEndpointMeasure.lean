import UV.KernelMeasure
import UV.PositiveLaplace
import UV.Gap
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The literal logarithmic endpoint law from `eq:endpoint-measure-example`.
The change of variable is proved for extended nonnegative integrals, so the
divergent higher moments are not replaced by totalized Bochner integrals. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace UV

def endpointLogDensity (r τ : ℝ) : ℝ :=
  τ ^ (r - 1) / (Real.log (1 / τ)) ^ 2

def endpointLogMeasure (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 (Real.exp (-1)))).withDensity
    (fun τ => ENNReal.ofReal (endpointLogDensity r τ))

theorem endpointLogDensity_measurable (r : ℝ) : Measurable (endpointLogDensity r) := by
  unfold endpointLogDensity
  fun_prop

theorem endpointLogDensity_nonneg (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ endpointLogDensity r τ := by
  exact div_nonneg (Real.rpow_nonneg hτ _) (sq_nonneg _)

theorem endpoint_exp_neg_image :
    (fun u : ℝ => Real.exp (-u)) '' Ioi 1 = Ioo 0 (Real.exp (-1)) := by
  ext τ
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg hu)⟩
  · intro hτ
    refine ⟨-Real.log τ, ?_, ?_⟩
    · have hlog := Real.strictMonoOn_log hτ.1 (Real.exp_pos (-1)) hτ.2
      rw [Real.log_exp] at hlog
      change 1 < -Real.log τ
      linarith
    · simp only [neg_neg, Real.exp_log hτ.1]

theorem endpointLogDensity_change (r s u : ℝ) :
    Real.exp (-u) * (endpointLogDensity r (Real.exp (-u)) *
      (Real.exp (-u)) ^ (-s)) = Real.exp ((s - r) * u) / u ^ 2 := by
  unfold endpointLogDensity
  rw [one_div, Real.log_inv, Real.log_exp, neg_neg,
    ← Real.exp_mul, ← Real.exp_mul]
  calc
    _ = (Real.exp (-u) * Real.exp (-u * (r - 1)) * Real.exp (-u * -s)) / u ^ 2 := by
      ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- Exact moment transformation, valid also when either side is infinite. -/
theorem endpointLogMeasure_moment_change (r s : ℝ) :
    inverseMoment (endpointLogMeasure r) s =
      ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp ((s - r) * u) / u ^ 2) := by
  unfold inverseMoment endpointLogMeasure
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Ioo 0 (Real.exp (-1)) = Ioo 0 (Real.exp (-1)) :=
    inter_eq_right.mpr Ioo_subset_Ioi_self
  rw [hset, lintegral_withDensity_eq_lintegral_mul _
    (endpointLogDensity_measurable r).ennreal_ofReal (by fun_prop)]
  have hderiv (u : ℝ) (_hu : u ∈ Ioi (1 : ℝ)) :
      HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) (Ioi 1) u := by
    convert (((hasDerivAt_id u).neg).exp).hasDerivWithinAt using 1
    simp
  have hinj : InjOn (fun u : ℝ => Real.exp (-u)) (Ioi (1 : ℝ)) := by
    intro u _ v _ h
    exact neg_injective (Real.exp_injective h)
  rw [← endpoint_exp_neg_image,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [Pi.mul_apply, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [← ENNReal.ofReal_mul (endpointLogDensity_nonneg r (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, endpointLogDensity_change]

theorem endpoint_inverse_square_integral :
    (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (1 / u ^ 2)) = 1 := by
  have hfun : (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (1 / u ^ 2)) =
      ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-(2 : ℝ))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_trans zero_le_one hu.le
    dsimp only
    rw [Real.rpow_neg hu0, Real.rpow_two, one_div]
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1))]
  · rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (le_trans zero_le_one hu.le) _

/-- The endpoint moment is exactly one, with no epsilon loss. -/
theorem endpointLogMeasure_endpoint_moment (r : ℝ) :
    inverseMoment (endpointLogMeasure r) r = 1 := by
  rw [endpointLogMeasure_moment_change]
  simp only [sub_self, zero_mul, Real.exp_zero]
  exact endpoint_inverse_square_integral

theorem exponential_over_square_lower {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    δ ^ 2 / 2 ≤ Real.exp (δ * u) / u ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (δ * u) (mul_pos hδ hu).le 2
  norm_num only [Nat.factorial, Nat.cast_ofNat] at h
  apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
  nlinarith

/-- Every strictly higher inverse moment diverges. -/
theorem endpointLogMeasure_higher_moment {r δ : ℝ} (hδ : 0 < δ) :
    inverseMoment (endpointLogMeasure r) (r + δ) = ⊤ := by
  rw [endpointLogMeasure_moment_change]
  apply top_unique
  calc
    ⊤ = ∫⁻ _u in Ioi (1 : ℝ), ENNReal.ofReal (δ ^ 2 / 2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
      exact (ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))).symm
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro u hu
      apply ENNReal.ofReal_le_ofReal
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      simpa only [add_sub_cancel_left] using exponential_over_square_lower hδ hu0

theorem endpointLogMeasure_ae_support (r : ℝ) :
    ∀ᵐ τ ∂endpointLogMeasure r, τ ∈ Ioo 0 (Real.exp (-1)) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioo

theorem endpointLogMeasure_no_atom (r τ : ℝ) : endpointLogMeasure r {τ} = 0 := by
  unfold endpointLogMeasure
  exact measure_singleton τ

theorem endpointLogMeasure_total_mass_eq (r : ℝ) :
    endpointLogMeasure r univ = inverseMoment (endpointLogMeasure r) 0 := by
  have hs : (endpointLogMeasure r).restrict (Ioi 0) = endpointLogMeasure r :=
    Measure.restrict_eq_self_of_ae_mem ((endpointLogMeasure_ae_support r).mono fun _ hτ => hτ.1)
  simp only [inverseMoment, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, hs, lintegral_one]

theorem endpointLogMeasure_mass_le_one {r : ℝ} (hr : 0 ≤ r) :
    endpointLogMeasure r univ ≤ 1 := by
  rw [endpointLogMeasure_total_mass_eq, endpointLogMeasure_moment_change,
    ← endpoint_inverse_square_integral]
  apply setLIntegral_mono' measurableSet_Ioi
  intro u hu
  apply ENNReal.ofReal_le_ofReal
  have hExp : Real.exp ((0 - r) * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (le_trans zero_le_one hu.le))
  exact div_le_div_of_nonneg_right hExp (sq_nonneg _)

theorem endpointLogMeasure_finite {r : ℝ} (hr : 0 ≤ r) : IsFiniteMeasure (endpointLogMeasure r) :=
  ⟨lt_of_le_of_lt (endpointLogMeasure_mass_le_one hr) (by norm_num)⟩

theorem endpointLogMeasure_ne_zero (r : ℝ) : endpointLogMeasure r ≠ 0 := by
  intro h
  have hm := endpointLogMeasure_endpoint_moment r
  rw [h, inverseMoment] at hm
  simp only [Measure.restrict_zero, lintegral_zero_measure, zero_ne_one] at hm

/-- Its support reaches zero: no strictly positive lower support bound is
compatible with the proved divergent higher moments. -/
theorem endpointLogMeasure_no_positive_gap {r : ℝ} (hr : 0 ≤ r) {a : ℝ} (ha : 0 < a) :
    ¬ ∀ᵐ τ ∂endpointLogMeasure r, a ≤ τ := by
  letI := endpointLogMeasure_finite hr
  intro hgap
  have hfin := positive_gap_inverseMoment_finite (endpointLogMeasure r) ha hgap
    (show 0 ≤ r + 1 by linarith)
  rw [endpointLogMeasure_higher_moment (by norm_num : (0 : ℝ) < 1)] at hfin
  exact lt_irrefl ⊤ hfin

theorem endpointLogMeasure_exponential_integrable {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    Integrable (fun τ : ℝ => Real.exp (s * τ)) (endpointLogMeasure r) := by
  letI := endpointLogMeasure_finite hr
  apply (integrable_const (μ := endpointLogMeasure r)
    (Real.exp (|s| * Real.exp (-1)))).mono' (by fun_prop)
  filter_upwards [endpointLogMeasure_ae_support r] with τ hτ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self s) hτ.1.le).trans
    (mul_le_mul_of_nonneg_left hτ.2.le (abs_nonneg s))

/-- Bounded upper support gives an entire Laplace transform even though
every inverse moment strictly above r is infinite. -/
theorem endpointLogMeasure_laplace_entire {r : ℝ} (hr : 0 ≤ r) :
    Differentiable ℂ (positiveComplexLaplace (endpointLogMeasure r)) := by
  intro z
  have hR : 0 < |z.re| + 1 := by positivity
  have hp : ∀ᵐ τ ∂endpointLogMeasure r, 0 < τ :=
    (endpointLogMeasure_ae_support r).mono fun _ hτ => hτ.1
  have hexp (s : ℝ) (_hs : 0 < s) (_hsR : s < |z.re| + 1) :=
    endpointLogMeasure_exponential_integrable hr s
  have hz : -(|z.re| + 1) < z.re := by have := neg_abs_le z.re; linarith
  have hd := positive_complex_moment_hasDerivAt hR hp hexp 0 hz
  have heq : positiveComplexMoment (endpointLogMeasure r) 0 =
      positiveComplexLaplace (endpointLogMeasure r) := by
    funext u
    simp only [positiveComplexMoment, pow_zero, one_mul, positiveComplexLaplace]
  rw [heq] at hd
  exact hd.differentiableAt

end UV
