import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Actual local resolvent distribution limits on a regular shell chart.
The test functions may take values in any complex Banach space, so the
normal coordinate can retain integrable transverse chart data. The
principal-value functional is defined by its regular divided difference. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology Interval

namespace UV

def localResolvent (η ε x : ℝ) : ℂ := ((x : ℂ) + Complex.I * (η * ε : ℝ))⁻¹

theorem localResolvent_denominator_ne {η ε : ℝ} (hη : η ≠ 0) (hε : ε ≠ 0) (x : ℝ) :
    (x : ℂ) + Complex.I * (η * ε : ℝ) ≠ 0 := by
  intro hh
  have hi := congrArg Complex.im hh
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at hi
  exact mul_ne_zero hη hε hi

theorem localResolvent_continuous {η ε : ℝ} (hη : η ≠ 0) (hε : ε ≠ 0) :
    Continuous (localResolvent η ε) := by
  unfold localResolvent
  exact (Complex.continuous_ofReal.add continuous_const).inv₀
    (localResolvent_denominator_ne hη hε)

theorem localResolvent_decomposition {η : ℝ} (hη : η ^ 2 = 1) (ε x : ℝ) :
    localResolvent η ε x = (x / (x ^ 2 + ε ^ 2) : ℝ) -
      Complex.I * (η * ε / (x ^ 2 + ε ^ 2) : ℝ) := by
  have hs : Complex.normSq ((x : ℂ) + Complex.I * (η * ε : ℝ)) = x ^ 2 + ε ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
    nlinarith [hη]
  apply Complex.ext
  · simp only [localResolvent, Complex.inv_re, hs, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  · simp only [localResolvent, Complex.inv_im, hs, Complex.sub_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, zero_sub, neg_div]

theorem localResolvent_regular_factor_bound (η ε x : ℝ) :
    ‖(x : ℂ) * localResolvent η ε x‖ ≤ 1 := by
  by_cases hz : (x : ℂ) + Complex.I * (η * ε : ℝ) = 0
  · simp only [localResolvent, hz, inv_zero, mul_zero, norm_zero, zero_le_one]
  · rw [norm_mul, localResolvent, norm_inv, ← div_eq_mul_inv]
    apply (div_le_one (norm_pos_iff.mpr hz)).mpr
    have hh := Complex.abs_re_le_norm ((x : ℂ) + Complex.I * (η * ε : ℝ))
    simpa [Complex.norm_real, Real.norm_eq_abs] using hh

theorem localResolvent_interval_integral {R ε η : ℝ}
    (hε : 0 < ε) (hη : η ^ 2 = 1) :
    (∫ x in -R..R, localResolvent η ε x) =
      -Complex.I * (2 * η * Real.arctan (R / ε) : ℝ) := by
  have hd (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hreal : Continuous (fun x : ℝ => x / (x ^ 2 + ε ^ 2)) := by
    apply Continuous.div continuous_id (by fun_prop)
    exact fun x => (hd x).ne'
  have himag : Continuous (fun x : ℝ => ε / (x ^ 2 + ε ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    exact fun x => (hd x).ne'
  have hodd : (∫ x in -R..R, x / (x ^ 2 + ε ^ 2)) = 0 := by
    have hh := intervalIntegral.integral_comp_neg (fun x : ℝ => x / (x ^ 2 + ε ^ 2))
      (a := -R) (b := R)
    simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at hh
    linarith
  have hatan : (∫ x in -R..R, ε / (x ^ 2 + ε ^ 2)) =
      2 * Real.arctan (R / ε) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan (y / ε))
        (ε / (x ^ 2 + ε ^ 2)) x := by
      convert ((hasDerivAt_id x).div_const ε).arctan using 1
      simp only [id_eq]
      field_simp
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hderiv x) (himag.intervalIntegrable (-R) R)
    simpa only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul] using hh
  have himagη : Continuous (fun x : ℝ => η * ε / (x ^ 2 + ε ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => (hd x).ne')
  have hiη : (∫ x in -R..R, η * ε / (x ^ 2 + ε ^ 2)) =
      η * (2 * Real.arctan (R / ε)) := by
    calc
      _ = ∫ x in -R..R, η * (ε / (x ^ 2 + ε ^ 2)) := by
        congr 1
        funext x
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hatan]
  have hrc : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ))
      volume (-R) R := (Complex.continuous_ofReal.comp hreal).intervalIntegrable (-R) R
  have hic : IntervalIntegrable (fun x : ℝ => Complex.I *
      ((η * ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (continuous_const.mul (Complex.continuous_ofReal.comp himagη)).intervalIntegrable (-R) R
  simp_rw [localResolvent_decomposition hη]
  rw [intervalIntegral.integral_sub hrc hic,
    intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, zero_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hiη]
  push_cast
  ring

theorem localResolvent_interval_limit {R η : ℝ} (hR : 0 < R) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => ∫ x in -R..R, localResolvent η ε x) (𝓝[>] 0)
      (𝓝 (-Complex.I * (η * Real.pi : ℝ))) := by
  have hdiv : Tendsto (fun ε : ℝ => R / ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hR
  have hAt := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hh := (Complex.continuous_ofReal.tendsto (2 * η * (Real.pi / 2))).comp
    (hAt.const_mul (2 * η))
  have ht := hh.const_mul (-Complex.I)
  have he : -Complex.I * ((2 * η * (Real.pi / 2) : ℝ) : ℂ) =
      -Complex.I * (η * Real.pi : ℝ) := by push_cast; ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (localResolvent_interval_integral hε hη).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def localPrincipalValue (R : ℝ) (φ : ℝ → E) : E :=
  ∫ x in -R..R, dslope φ 0 x

def localResolventPair (R η ε : ℝ) (φ : ℝ → E) : E :=
  ∫ x in -R..R, localResolvent η ε x • φ x

theorem localResolvent_test_decomposition (φ : ℝ → E) (η ε x : ℝ) :
    localResolvent η ε x • φ x =
      ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x +
        localResolvent η ε x • φ 0 := by
  have hd : (x : ℂ) • dslope φ 0 x = φ x - φ 0 := by
    calc
      _ = x • dslope φ 0 x := IsScalarTower.algebraMap_smul ℂ x (dslope φ 0 x)
      _ = φ x - φ 0 := by simpa only [sub_zero] using sub_smul_dslope φ 0 x
  rw [mul_comm, mul_smul, hd, smul_sub]
  abel

theorem localPrincipalValue_integrable {R : ℝ} (hR : 0 < R) {φ : ℝ → E}
    (hc : ContinuousOn φ (Icc (-R) R)) (hd : DifferentiableAt ℝ φ 0) :
    IntervalIntegrable (dslope φ 0) volume (-R) R := by
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  exact hds.intervalIntegrable_of_Icc (by linarith)

theorem localResolvent_regular_limit {R η : ℝ} (hR : 0 < R) (hη : η ≠ 0)
    {φ : ℝ → E} (hc : ContinuousOn φ (Icc (-R) R)) (hd : DifferentiableAt ℝ φ 0) :
    Tendsto (fun ε : ℝ => ∫ x in -R..R,
      ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x) (𝓝[>] 0)
      (𝓝 (localPrincipalValue R φ)) := by
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  have hI := localPrincipalValue_integrable hR hc hd
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖dslope φ 0 x‖)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hk := Complex.continuous_ofReal.mul (localResolvent_continuous hη (ne_of_gt hε))
    exact (hk.continuousOn.smul hds).intervalIntegrable_of_Icc (by linarith) |>.def'.aestronglyMeasurable
  · exact Eventually.of_forall (fun ε => Eventually.of_forall fun x _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (localResolvent_regular_factor_bound η ε x)
        (norm_nonneg _)).trans_eq (one_mul _))
  · exact hI.norm
  · have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    intro _
    have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hk : Tendsto (fun ε : ℝ => (x : ℂ) * localResolvent η ε x)
        (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      have hs : ContinuousAt (fun ε : ℝ => (x : ℂ) + Complex.I * (η * ε : ℝ)) 0 := by
        fun_prop
      have hh := (hs.inv₀ (by simpa using hz)).tendsto.mono_left
        (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [localResolvent, mul_zero, Complex.ofReal_zero, zero_add, add_zero,
        mul_inv_cancel₀ hz] using hh.const_mul (x : ℂ)
    simpa only [one_smul] using hk.smul (tendsto_const_nhds (x := dslope φ 0 x))

/-- The actual tested resolvent converges to PV minus the signed delta
term. The boundary distribution is derived from the regulated integral. -/
theorem local_sokhotski_plemelj [CompleteSpace E] {R η : ℝ} (hR : 0 < R) (hη : η ^ 2 = 1)
    {φ : ℝ → E} (hc : ContinuousOn φ (Icc (-R) R)) (hd : DifferentiableAt ℝ φ 0) :
    Tendsto (fun ε : ℝ => localResolventPair R η ε φ) (𝓝[>] 0)
      (𝓝 (localPrincipalValue R φ - (Complex.I * (η * Real.pi : ℝ)) • φ 0)) := by
  have hηne : η ≠ 0 := by intro hh; simp [hh] at hη
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  have ht := (localResolvent_regular_limit hR hηne hc hd).add
    ((localResolvent_interval_limit hR hη).smul (tendsto_const_nhds (x := φ 0)))
  simp only [neg_mul, neg_smul, ← sub_eq_add_neg] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hk := localResolvent_continuous hηne (ne_of_gt hε)
  have hi : IntervalIntegrable (fun x : ℝ =>
      ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x) volume (-R) R :=
    ((Complex.continuous_ofReal.mul hk).continuousOn.smul hds).intervalIntegrable_of_Icc
      (by linarith : -R ≤ R)
  unfold localResolventPair
  simp_rw [localResolvent_test_decomposition]
  rw [intervalIntegral.integral_add hi ((hk.smul continuous_const).intervalIntegrable (-R) R),
    intervalIntegral.integral_smul_const]

end UV
