import UV.ExpandedNormalWordNeutralGreen
import UV.ExpandedRadialOperatorRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import UV.ExpandedNeutralRadialKernel
import UV.ExpandedNeutralRadialOperator
import UV.ExpandedRadialOperatorComplex
import UV.ExpandedRadialOperatorForm
import UV.ExpandedRadialOperatorEnergy
import UV.ExpandedRadialOperatorFormCore
import UV.ExpandedRadialOperatorCutoffEnergy
import UV.ExpandedRadialSpectralBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The neutral singular radial operator, its actual smooth-test
Friedrichs form closure, complete spectral form identity, and Green-row
tip bounds. The proof blocks share one compilation unit so that their
common analytic imports are loaded once. Each block closes its own
section and keeps its public declaration names. -/

/-! ## ExpandedNeutralRadialForcing -/

/-! Endpoint regularity and finite energy for the actual neutral Green
response to smooth interior tests. The support condition makes the left
primitive vanish near zero; no endpoint estimate is assumed. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology InnerProductSpace

namespace UV.ExpandedNeutralRadial

private theorem primitive_zero_germ (q : ℝ → ℝ)
    (hq : q =ᶠ[𝓝 0] fun _ => 0) :
    (fun r => ∫ s in (0 : ℝ)..r, q s) =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with r hr
  calc
    (∫ s in (0 : ℝ)..r, q s) = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hsub (ordConnected_Ioo.uIcc_subset hab hr hs)
    _ = 0 := intervalIntegral.integral_zero

theorem neutralForcing_left_zero_germ (f : ℝ → ℝ)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    (fun r => ∫ s in (0 : ℝ)..r, neutralLeft s * f s) =ᶠ[𝓝 0] fun _ => 0 := by
  apply primitive_zero_germ
  have hz := notMem_tsupport_iff_eventuallyEq.mp
    (show (0 : ℝ) ∉ tsupport f from fun h => lt_irrefl 0 (hsupp h).1)
  filter_upwards [hz] with r hr
  simp [hr]

theorem neutralForcing_right_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    Continuous (fun r => neutralRight r * f r) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply (continuousAt_const (y := (0 : ℝ))).congr
    have hz := notMem_tsupport_iff_eventuallyEq.mp
      (show (0 : ℝ) ∉ tsupport f from fun h => lt_irrefl 0 (hsupp h).1)
    filter_upwards [hz] with x hx
    simp [hx]
  · exact ((continuousAt_id.inv₀ hr).sub (continuousAt_id.pow 2)).mul hf.continuousAt

theorem neutralForcing_primitives_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    Continuous (fun r => ∫ s in (0 : ℝ)..r, neutralLeft s * f s) ∧
      Continuous (fun r => ∫ s in r..(1 : ℝ), neutralRight s * f s) := by
  constructor
  · exact (intervalIntegral.differentiable_integral_of_continuous
      ((continuous_id.pow 2).mul hf)).continuous
  · have h := (intervalIntegral.differentiable_integral_of_continuous
      (a := (1 : ℝ)) (neutralForcing_right_continuous f hf hsupp)).continuous.neg
    convert h using 1
    funext r
    exact intervalIntegral.integral_symm _ _

theorem neutralForcing_applied_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) : Continuous (neutralGreenApplied f) := by
  obtain ⟨hA, hB⟩ := neutralForcing_primitives_continuous f hf hsupp
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply (((continuous_id.pow 2).mul hB).div_const 3).continuousAt.congr
    filter_upwards [neutralForcing_left_zero_germ f hsupp] with x hx
    dsimp only [neutralGreenApplied]
    rw [hx, mul_zero, zero_add]
    rfl
  · exact ((((continuousAt_id.inv₀ hr).sub (continuousAt_id.pow 2)).mul hA.continuousAt).add
      ((continuousAt_id.pow 2).mul hB.continuousAt)).div_const 3

theorem neutralForcing_gradient_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) : Continuous (neutralGreenGradient f) := by
  obtain ⟨hA, hB⟩ := neutralForcing_primitives_continuous f hf hsupp
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply ((((continuous_const (y := (2 : ℝ))).mul continuous_id).mul hB).div_const 3).continuousAt.congr
    filter_upwards [neutralForcing_left_zero_germ f hsupp] with x hx
    dsimp only [neutralGreenGradient]
    rw [hx, mul_zero, zero_add]
    rfl
  · exact (((((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hr)).neg.sub
      (continuousAt_const.mul continuousAt_id)).mul hA.continuousAt).add
      ((continuousAt_const.mul continuousAt_id).mul hB.continuousAt)).div_const 3

theorem neutralForcing_potential_energy_continuous (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    Continuous (fun r => (2 / r ^ 2) * neutralGreenApplied f r ^ 2) := by
  have hU := neutralForcing_applied_continuous f hf hsupp
  have hB := (neutralForcing_primitives_continuous f hf hsupp).2
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply ((((continuous_const (y := (2 : ℝ))).mul (continuous_id.pow 2)).mul (hB.pow 2)).div_const 9).continuousAt.congr
    filter_upwards [neutralForcing_left_zero_germ f hsupp] with x hx
    dsimp only [neutralGreenApplied]
    rw [hx, mul_zero, zero_add]
    dsimp only [neutralLeft, id]
    by_cases hx0 : x = 0
    · simp [hx0]
    · field_simp; ring
  · exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr)).mul
      (hU.continuousAt.pow 2)

theorem neutralGreenApplied_smooth_interior (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (neutralGreenApplied f) (Ioo 0 1) := by
  let A := fun x => ∫ s in (0 : ℝ)..x, neutralLeft s * f s
  let B := fun x => ∫ s in x..(1 : ℝ), neutralRight s * f s
  have hL : ContDiffOn ℝ ∞ neutralLeft (Ioo 0 1) := contDiffOn_id.pow 2
  have hR : ContDiffOn ℝ ∞ neutralRight (Ioo 0 1) :=
    (contDiffOn_id.inv (fun _ hx => hx.1.ne')).sub (contDiffOn_id.pow 2)
  have hmL : Continuous (fun s => neutralLeft s * f s) :=
    (continuous_id.pow 2).mul hf.continuous
  have hmR : ContinuousOn (fun s => neutralRight s * f s) (Ioi 0) :=
    fun s hs => ((neutralRight_hasDerivAt hs).continuousAt.mul hf.continuous.continuousAt).continuousWithinAt
  have hA (r : ℝ) : HasDerivAt A (neutralLeft r * f r) r := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hmL.intervalIntegrable _ _
    · exact hmL.stronglyMeasurableAtFilter _ _
    · exact hmL.continuousAt
  have hB (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt B (-(neutralRight r * f r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2.le]
      exact hmR.mono (fun _ ht => hr.1.trans_le ht.1)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmR r hr.1
    · exact (neutralRight_hasDerivAt hr.1).continuousAt.mul hf.continuous.continuousAt
  have hAS : ContDiffOn ℝ ∞ A (Ioo 0 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r _ => (hA r).differentiableAt.differentiableWithinAt,
      (hL.mul hf.contDiffOn).congr (fun r _ => (hA r).deriv)⟩
  have hBS : ContDiffOn ℝ ∞ B (Ioo 0 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr => (hB r hr).differentiableAt.differentiableWithinAt,
      (hR.mul hf.contDiffOn).neg.congr (fun r hr => (hB r hr).deriv)⟩
  exact ((hR.mul hAS).add (hL.mul hBS)).div_const 3

theorem neutralForcing_energy_identity (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    Integrable (fun r => neutralGreenGradient f r ^ 2 +
      (2 / r ^ 2) * neutralGreenApplied f r ^ 2) radialMeasure ∧
      (∫ r, neutralGreenGradient f r ^ 2 + (2 / r ^ 2) * neutralGreenApplied f r ^ 2
        ∂radialMeasure) = ∫ r, neutralGreenApplied f r * f r ∂radialMeasure := by
  let u := neutralGreenApplied f
  let g := neutralGreenGradient f
  have hU : Continuous u := neutralForcing_applied_continuous f hf hsupp
  have hG : Continuous g := neutralForcing_gradient_continuous f hf hsupp
  have hE : Integrable (fun r => g r ^ 2 + (2 / r ^ 2) * u r ^ 2) radialMeasure :=
    ((hG.pow 2).add (neutralForcing_potential_energy_continuous f hf hsupp)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hUF : Integrable (fun r => u r * f r) radialMeasure :=
    (hU.mul hf).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (fun x => u x * g x)
        ((g r ^ 2 + (2 / r ^ 2) * u r ^ 2) - u r * f r) r := by
    convert (neutralGreen_solves f hf hr).1.mul (neutralGreen_solves f hf hr).2 using 1
    dsimp only [u, g]
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) (hU.mul hG).continuousOn hD
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mpr
      (hE.sub hUF))
  have hz : (∫ r, (g r ^ 2 + (2 / r ^ 2) * u r ^ 2) - u r * f r ∂radialMeasure) = 0 := by
    simpa only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      radialMeasure, u, (neutralGreenApplied_boundary_values f).1,
      (neutralGreenApplied_boundary_values f).2, zero_mul, sub_self] using hI
  refine ⟨hE, ?_⟩
  rw [integral_sub hE hUF] at hz
  exact sub_eq_zero.mp hz

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialForcingBounds -/

/-! The actual L² neutral Green image has the smooth interior, endpoint
bounds, and exact singular energy needed for Dirichlet-form approximation. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology InnerProductSpace

namespace UV.ExpandedNeutralRadial

theorem neutralResponse_realization (f : RealRadialL2) :
    regularRadial (neutralResponse f) (neutralResponse_continuous f) = neutralGreenOperator f := by
  apply Lp.ext
  filter_upwards [regularRadial_coe (neutralResponse f) (neutralResponse_continuous f),
    neutralGreenOperator_coe f] with r hr hs
  exact hr.trans hs.symm

theorem neutralResponse_differential_equation (f : ℝ → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (neutralResponse (regularRadial f hf)) (neutralGreenGradient f r) r ∧
      HasDerivAt (neutralGreenGradient f)
        ((2 / r ^ 2) * neutralResponse (regularRadial f hf) r - f r) r := by
  have hW (x : ℝ) (hx : x ∈ Ioo 0 1) :
      neutralResponse (regularRadial f hf) x = neutralGreenApplied f x :=
    neutralResponse_at_continuous _ f hf (regularRadial_coe f hf) hx
  constructor
  · apply (neutralGreen_solves f hf hr).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hW x hx
  · rw [hW r hr]
    exact (neutralGreen_solves f hf hr).2

theorem neutralResponse_smooth_interior (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (neutralResponse (regularRadial f hf.continuous)) (Ioo 0 1) :=
  (neutralGreenApplied_smooth_interior f hf).congr
    (fun _ hr => neutralResponse_at_continuous _ f hf.continuous (regularRadial_coe f hf.continuous) hr)

theorem neutralForcing_potential_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    Integrable (fun r => potential (3 * 0) r * neutralResponse (regularRadial f hf) r ^ 2)
      radialMeasure := by
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  apply ((neutralForcing_potential_energy_continuous f hf hsupp).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).congr
  filter_upwards [hmem] with r hr
  rw [neutralResponse_at_continuous _ f hf (regularRadial_coe f hf) hr]
  simp [potential]

theorem neutralForcing_energy (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    radialEnergy 0 (neutralResponse (regularRadial f hf)) =
      ⟪regularRadial f hf, neutralGreenOperator (regularRadial f hf)⟫_ℝ := by
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  unfold radialEnergy
  calc
    _ = ∫ r, neutralGreenGradient f r ^ 2 + (2 / r ^ 2) * neutralGreenApplied f r ^ 2
        ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      rw [(neutralResponse_differential_equation f hf hr).1.deriv,
        neutralResponse_at_continuous _ f hf (regularRadial_coe f hf) hr]
      simp [potential]
    _ = ∫ r, neutralGreenApplied f r * f r ∂radialMeasure :=
      (neutralForcing_energy_identity f hf hsupp).2
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [regularRadial_coe f hf, neutralGreenOperator_coe (regularRadial f hf), hmem]
        with r hr hs hR
      change neutralGreenApplied f r * f r =
        neutralGreenOperator (regularRadial f hf) r * regularRadial f hf r
      rw [hr, hs, neutralResponse_at_continuous _ f hf (regularRadial_coe f hf) hR]

theorem neutralForcing_endpoint_bounds (f : ℝ → ℝ) (hf : Continuous f)
    (hsupp : tsupport f ⊆ Ioo 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ r ∈ Ioo 0 1, |neutralGreenGradient f r| ≤ M) ∧
      (∀ r ∈ Ioo 0 1, |neutralResponse (regularRadial f hf) r| ≤ M * r) ∧
      (∀ r ∈ Ioo 0 1, |neutralResponse (regularRadial f hf) r| ≤ M * (1 - r)) := by
  let u := neutralResponse (regularRadial f hf)
  let g := neutralGreenGradient f
  have hC : ContinuousOn u (Icc 0 1) := (neutralResponse_continuous _).continuousOn
  have h0 : u 0 = 0 := (neutralResponse_dirichlet _).1
  have h1 : u 1 = 0 := (neutralResponse_dirichlet _).2
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt u (g r) r :=
    (neutralResponse_differential_equation f hf hr).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((neutralForcing_gradient_continuous f hf hsupp).continuousOn : ContinuousOn g (Icc 0 1))
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (by norm_num))
  have hg (r : ℝ) (hr : r ∈ Ioo 0 1) : |g r| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM r ⟨hr.1.le, hr.2.le⟩
  refine ⟨M, hM0, hg, ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope u g hr.1
      (hC.mono fun y hy => ⟨hy.1, hy.2.trans hr.2.le⟩)
      (fun y hy => hdu y ⟨hy.1, hy.2.trans hr.2⟩)
    have he : g x * r = u r := by
      simp only [h0, sub_zero] at hslope
      exact (eq_div_iff (ne_of_gt hr.1)).mp hslope
    calc
      |u r| = |g x| * r := by rw [← he, abs_mul, abs_of_pos hr.1]
      _ ≤ M * r := mul_le_mul_of_nonneg_right (hg x ⟨hx.1, hx.2.trans hr.2⟩) hr.1.le
  · intro r hr
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope u g hr.2
      (hC.mono fun y hy => ⟨hr.1.le.trans hy.1, hy.2⟩)
      (fun y hy => hdu y ⟨hr.1.trans hy.1, hy.2⟩)
    have he : g x * (1 - r) = -u r := by
      simpa only [h1, zero_sub] using (eq_div_iff (ne_of_gt (sub_pos.mpr hr.2))).mp hslope
    calc
      |u r| = |-u r| := (abs_neg _).symm
      _ = |g x| * (1 - r) := by rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hr.2)]
      _ ≤ M * (1 - r) := mul_le_mul_of_nonneg_right
        (hg x ⟨hr.1.trans hx.1, hx.2⟩) (sub_nonneg.mpr hr.2.le)

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialComplex -/

/-! The actual neutral integral operator on complex radial L², and its
positive self-adjoint unbounded inverse on the exact Green range. -/

noncomputable section
open Set MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace ComplexConjugate

namespace UV.ExpandedNeutralRadial

def neutralComplexGreenReal : ComplexRadialL2 →L[ℝ] ComplexRadialL2 :=
  (complexEmbed.comp (neutralGreenOperator)).comp realPart +
    Complex.I • (complexEmbed.comp (neutralGreenOperator)).comp imagPart

theorem neutralComplexGreenReal_apply (f : ComplexRadialL2) :
    neutralComplexGreenReal f = complexEmbed (neutralGreenOperator (realPart f)) +
      Complex.I • complexEmbed (neutralGreenOperator (imagPart f)) := rfl

theorem neutralComplexGreenReal_I (f : ComplexRadialL2) :
    neutralComplexGreenReal (Complex.I • f) = Complex.I • neutralComplexGreenReal f := by
  rw [neutralComplexGreenReal_apply, realPart_I_smul, imagPart_I_smul, map_neg, map_neg,
    neutralComplexGreenReal_apply, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact add_comm _ _

/-- The extension is genuinely complex-linear and continuous. -/
def neutralComplexGreen : ComplexRadialL2 →L[ℂ] ComplexRadialL2 where
  toFun := neutralComplexGreenReal
  map_add' := (neutralComplexGreenReal).map_add
  map_smul' z f := by
    rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul,
      neutralComplexGreenReal_I, RingHom.id_apply]
  cont := (neutralComplexGreenReal).continuous

theorem neutralComplexGreen_apply (f : ComplexRadialL2) :
    neutralComplexGreen f = complexEmbed (neutralGreenOperator (realPart f)) +
      Complex.I • complexEmbed (neutralGreenOperator (imagPart f)) := rfl

@[simp] theorem realPart_neutralComplexGreen  (f : ComplexRadialL2) :
    realPart (neutralComplexGreen f) = neutralGreenOperator (realPart f) := by
  simp [neutralComplexGreen_apply]

@[simp] theorem imagPart_neutralComplexGreen  (f : ComplexRadialL2) :
    imagPart (neutralComplexGreen f) = neutralGreenOperator (imagPart f) := by
  simp [neutralComplexGreen_apply]

theorem neutralComplexGreen_injective : Function.Injective (neutralComplexGreen) := by
  intro f g h
  apply complex_parts_ext
  · apply neutralGreenOperator_injective
    simpa using congrArg realPart h
  · apply neutralGreenOperator_injective
    simpa using congrArg imagPart h

theorem neutralComplexGreen_symmetric :
    (neutralComplexGreen).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪neutralComplexGreen f, g⟫_ℂ = ⟪f, neutralComplexGreen g⟫_ℂ
  rw [complex_inner_decomposition, complex_inner_decomposition]
  simp only [realPart_neutralComplexGreen, imagPart_neutralComplexGreen]
  have hs (a b : RealRadialL2) :
      ⟪neutralGreenOperator a, b⟫_ℝ = ⟪a, neutralGreenOperator b⟫_ℝ :=
    neutralGreenOperator_symmetric a b
  simp only [hs]

theorem neutralComplexGreen_nonneg (f : ComplexRadialL2) :
    0 ≤ (⟪neutralComplexGreen f, f⟫_ℂ).re := by
  rw [complex_inner_decomposition]
  simp only [realPart_neutralComplexGreen, imagPart_neutralComplexGreen, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  exact add_nonneg (neutralGreen_nonneg _) (neutralGreen_nonneg _)

theorem neutralComplexGreen_isPositive : (neutralComplexGreen).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
  exact ⟨neutralComplexGreen_symmetric, neutralComplexGreen_nonneg⟩

theorem neutralComplexGreen_compact : IsCompactOperator (neutralComplexGreen) := by
  have h := (neutralGreenOperator_compact).clm_comp complexEmbed
  exact (h.comp_clm realPart).add ((h.comp_clm imagPart).smul Complex.I)

/-- A genuine unbounded operator on the complex radial quantum Hilbert
space, with the actual complex Green range as its domain. -/
def neutralComplexOperator : ComplexRadialL2 →ₗ.[ℂ] ComplexRadialL2 :=
  inverseOperator (neutralComplexGreen) (neutralComplexGreen_injective)

theorem neutralComplexOperator_dense_domain :
    Dense ((neutralComplexOperator).domain : Set ComplexRadialL2) :=
  inverse_domain_dense _ (neutralComplexGreen_injective) (neutralComplexGreen_symmetric)

theorem neutralComplexOperator_selfAdjoint :
    IsSelfAdjoint (neutralComplexOperator) :=
  inverse_selfAdjoint _ (neutralComplexGreen_injective) (neutralComplexGreen_symmetric)

theorem neutralComplexOperator_closed :
    (neutralComplexOperator).IsClosed :=
  (neutralComplexOperator_selfAdjoint).isClosed

theorem neutralComplexGreen_operator
    (u : (neutralComplexOperator).domain) :
    neutralComplexGreen (neutralComplexOperator u) = u :=
  green_inverse _ (neutralComplexGreen_injective) u

theorem neutralComplexOperator_green (f : ComplexRadialL2) :
    neutralComplexOperator (rangeVector (neutralComplexGreen) f) = f :=
  inverse_green _ (neutralComplexGreen_injective) f

theorem neutralComplexOperator_nonneg
    (u : (neutralComplexOperator).domain) :
    0 ≤ (⟪neutralComplexOperator u, (u : ComplexRadialL2)⟫_ℂ).re := by
  rw [← neutralComplexGreen_operator u]
  change 0 ≤ RCLike.re
    (⟪neutralComplexOperator u, neutralComplexGreen (neutralComplexOperator u)⟫_ℂ)
  rw [inner_re_symm]
  exact neutralComplexGreen_nonneg (neutralComplexOperator u)

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialForm -/

/-! The actual neutral Green inverse represents a closed positive form.
The form derivative is the inverse of the actual bounded positive square
root; its domain and its representation identities are explicit. -/

noncomputable section
open Set
open UV.CollarEigenmode UV.ExpandedRadialOperator
open scoped InnerProductSpace Topology

namespace UV.ExpandedNeutralRadial

def neutralGreenSquareRoot : ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  CFC.sqrt (neutralComplexGreen)

theorem neutralGreenSquareRoot_nonneg : 0 ≤ neutralGreenSquareRoot :=
  CFC.sqrt_nonneg _

theorem neutralGreenSquareRoot_sq :
    neutralGreenSquareRoot * neutralGreenSquareRoot = neutralComplexGreen :=
  CFC.sqrt_mul_sqrt_self _ ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (neutralComplexGreen_isPositive))

theorem neutralGreenSquareRoot_sq_apply (f : ComplexRadialL2) :
    neutralGreenSquareRoot (neutralGreenSquareRoot f) = neutralComplexGreen f :=
  congrArg (fun T : ComplexRadialL2 →L[ℂ] ComplexRadialL2 => T f) (neutralGreenSquareRoot_sq)

theorem neutralGreenSquareRoot_injective :
    Function.Injective (neutralGreenSquareRoot) := by
  intro f g h
  apply neutralComplexGreen_injective
  rw [← neutralGreenSquareRoot_sq_apply, ← neutralGreenSquareRoot_sq_apply, h]

theorem neutralGreenSquareRoot_symmetric :
    (neutralGreenSquareRoot).toLinearMap.IsSymmetric :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (neutralGreenSquareRoot_nonneg)).toLinearMap.1

/-- The closed square root of the unbounded operator, constructed by
inverting the bounded positive square root on its exact range. -/
def neutralFormDerivative : ComplexRadialL2 →ₗ.[ℂ] ComplexRadialL2 :=
  inverseOperator (neutralGreenSquareRoot) (neutralGreenSquareRoot_injective)

theorem neutralGreenSquareRoot_formDerivative
    (u : (neutralFormDerivative).domain) :
    neutralGreenSquareRoot (neutralFormDerivative u) = u :=
  green_inverse _ (neutralGreenSquareRoot_injective) u

theorem neutralFormDerivative_dense_domain :
    Dense ((neutralFormDerivative).domain : Set ComplexRadialL2) :=
  inverse_domain_dense _ (neutralGreenSquareRoot_injective) (neutralGreenSquareRoot_symmetric)

theorem neutralFormDerivative_selfAdjoint :
    IsSelfAdjoint (neutralFormDerivative) :=
  inverse_selfAdjoint _ (neutralGreenSquareRoot_injective) (neutralGreenSquareRoot_symmetric)

theorem neutralFormDerivative_closed :
    (neutralFormDerivative).IsClosed := (neutralFormDerivative_selfAdjoint).isClosed

theorem neutralForm_graph_complete :
    IsComplete ((neutralFormDerivative).graph : Set (ComplexRadialL2 × ComplexRadialL2)) :=
  (neutralFormDerivative_closed).isComplete

theorem neutralOperator_mem_form_domain
    (u : (neutralComplexOperator).domain) :
    (u : ComplexRadialL2) ∈ (neutralFormDerivative).domain := by
  refine ⟨neutralGreenSquareRoot (neutralComplexOperator u), ?_⟩
  exact (neutralGreenSquareRoot_sq_apply _).trans (neutralComplexGreen_operator u)

def neutralOperator_formVector
    (u : (neutralComplexOperator).domain) : (neutralFormDerivative).domain :=
  ⟨u, neutralOperator_mem_form_domain u⟩

theorem neutralFormDerivative_operator
    (u : (neutralComplexOperator).domain) :
    neutralFormDerivative (neutralOperator_formVector u) =
      neutralGreenSquareRoot (neutralComplexOperator u) := by
  apply neutralGreenSquareRoot_injective
  rw [neutralGreenSquareRoot_formDerivative, neutralGreenSquareRoot_sq_apply, neutralComplexGreen_operator]
  rfl

/-- The sesquilinear form with its actual domain. -/
def neutralForm
    (u v : (neutralFormDerivative).domain) : ℂ :=
  ⟪neutralFormDerivative u, neutralFormDerivative v⟫_ℂ

theorem neutralForm_nonneg
    (u : (neutralFormDerivative).domain) : 0 ≤ (neutralForm u u).re := by
  exact inner_self_nonneg (𝕜 := ℂ) (x := neutralFormDerivative u)

/-- Representation identity for every operator-domain vector against
every form-domain vector. -/
theorem neutralForm_represents_operator
    (u : (neutralComplexOperator).domain) (v : (neutralFormDerivative).domain) :
    neutralForm (neutralOperator_formVector u) v =
      ⟪neutralComplexOperator u, (v : ComplexRadialL2)⟫_ℂ := by
  unfold neutralForm
  rw [neutralFormDerivative_operator]
  have h := neutralGreenSquareRoot_symmetric (neutralComplexOperator u)
    (neutralFormDerivative v)
  change ⟪neutralGreenSquareRoot (neutralComplexOperator u), neutralFormDerivative v⟫_ℂ =
    ⟪neutralComplexOperator u, neutralGreenSquareRoot (neutralFormDerivative v)⟫_ℂ at h
  rw [neutralGreenSquareRoot_formDerivative] at h
  exact h

/-- Conversely, any form-domain vector with an L² representing vector
lies in the exact operator domain, and its operator image is that vector. -/
theorem neutralForm_representation_converse
    (u : (neutralFormDerivative).domain) (f : ComplexRadialL2)
    (h : ∀ v : (neutralFormDerivative).domain,
      neutralForm u v = ⟪f, (v : ComplexRadialL2)⟫_ℂ) :
    ∃ hu : (u : ComplexRadialL2) ∈ (neutralComplexOperator).domain,
      neutralComplexOperator ⟨u, hu⟩ = f := by
  have hB : neutralFormDerivative u = neutralGreenSquareRoot f := by
    apply ext_inner_right ℂ
    intro w
    have he := h (rangeVector (neutralGreenSquareRoot) w)
    change ⟪neutralFormDerivative u,
      inverseOperator (neutralGreenSquareRoot) (neutralGreenSquareRoot_injective)
        (rangeVector (neutralGreenSquareRoot) w)⟫_ℂ = ⟪f, neutralGreenSquareRoot w⟫_ℂ at he
    rw [inverse_green] at he
    exact he.trans (neutralGreenSquareRoot_symmetric f w).symm
  have hG : neutralComplexGreen f = u := by
    rw [← neutralGreenSquareRoot_sq_apply, ← hB, neutralGreenSquareRoot_formDerivative]
  refine ⟨⟨f, hG⟩, ?_⟩
  apply neutralComplexGreen_injective
  rw [neutralComplexGreen_operator]
  exact hG.symm

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialTestEnergy -/

/-! The quadratic form of the actual neutral operator equals the
singular Dirichlet energy on the real and complex smooth interior tests. -/

noncomputable section
open Set MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ContDiff InnerProductSpace

namespace UV.ExpandedNeutralRadial

theorem neutralOperator_test_energy (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    ⟪neutralOperator ⟨regularRadial u hu.continuous,
      neutralOperator_test_mem u hu hsupp⟩, regularRadial u hu.continuous⟫_ℝ =
      radialEnergy 0 u := by
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hV : Integrable (fun r => potential (3*0) r * u r ^ 2) radialMeasure := by
    have h : Integrable (fun r => potential (3*0) r * u r * u r) radialMeasure :=
      ((potential_test_continuous 0 u hu hsupp).mul hu.continuous).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    convert h using 1
    funext r
    ring
  have hD : Integrable (fun r => deriv u r ^ 2) radialMeasure :=
    (hu'.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hU : Integrable (fun r => u r * deriv (deriv u) r) radialMeasure :=
    (hu.continuous.mul (hu'.continuous_deriv (by simp))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [neutralOperator_on_test u hu hsupp, L2.inner_def]
  calc
    _ = ∫ r, dirichletExpression 0 u r * u r ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [regularRadial_coe (dirichletExpression 0 u)
        (testExpression_continuous 0 u hu hsupp), regularRadial_coe u hu.continuous]
        with r hr hs
      simp [hr, hs, mul_comm]
    _ = (∫ r, potential (3*0) r * u r ^ 2 ∂radialMeasure) -
        (∫ r, u r * deriv (deriv u) r ∂radialMeasure) := by
      rw [← integral_sub hV hU]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by dsimp [dirichletExpression]; ring)
    _ = radialEnergy 0 u := by
      rw [test_integrationByParts u hu hsupp, radialEnergy, integral_add hD hV]
      ring

theorem neutralComplexGreen_complexEmbed (f : RealRadialL2) :
    neutralComplexGreen (complexEmbed f) = complexEmbed (neutralGreenOperator f) := by
  simp [neutralComplexGreen_apply]

/-- Complex tests are parametrized by their arbitrary real and imaginary
smooth components; both are required to have support inside `(0,1)`. -/
theorem neutral_complex_test_inverse (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    neutralComplexGreen
      (complexEmbed (regularRadial (dirichletExpression 0 u) (testExpression_continuous 0 u hu hsu)) +
        Complex.I • complexEmbed (regularRadial (dirichletExpression 0 v) (testExpression_continuous 0 v hv hsv))) =
      complexEmbed (regularRadial u hu.continuous) +
        Complex.I • complexEmbed (regularRadial v hv.continuous) := by
  rw [map_add, map_smul, neutralComplexGreen_complexEmbed, neutralComplexGreen_complexEmbed,
    neutral_inverse_on_test u hu hsu, neutral_inverse_on_test v hv hsv]

theorem neutral_complex_test_mem (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    complexEmbed (regularRadial u hu.continuous) +
      Complex.I • complexEmbed (regularRadial v hv.continuous) ∈
        (neutralComplexOperator).domain :=
  ⟨_, neutral_complex_test_inverse u v hu hv hsu hsv⟩

theorem neutralComplexOperator_on_test (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    neutralComplexOperator
      ⟨complexEmbed (regularRadial u hu.continuous) +
          Complex.I • complexEmbed (regularRadial v hv.continuous),
        neutral_complex_test_mem u v hu hv hsu hsv⟩ =
      complexEmbed (regularRadial (dirichletExpression 0 u) (testExpression_continuous 0 u hu hsu)) +
        Complex.I • complexEmbed (regularRadial (dirichletExpression 0 v) (testExpression_continuous 0 v hv hsv)) := by
  apply neutralComplexGreen_injective
  rw [neutralComplexGreen_operator]
  exact (neutral_complex_test_inverse u v hu hv hsu hsv).symm

theorem neutralComplexOperator_test_energy (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    (⟪neutralComplexOperator
      ⟨complexEmbed (regularRadial u hu.continuous) +
          Complex.I • complexEmbed (regularRadial v hv.continuous),
        neutral_complex_test_mem u v hu hv hsu hsv⟩,
      complexEmbed (regularRadial u hu.continuous) +
        Complex.I • complexEmbed (regularRadial v hv.continuous)⟫_ℂ).re =
      radialEnergy 0 u + radialEnergy 0 v := by
  have hU := neutralOperator_test_energy u hu hsu
  have hV := neutralOperator_test_energy v hv hsv
  rw [neutralOperator_on_test u hu hsu] at hU
  rw [neutralOperator_on_test v hv hsv] at hV
  rw [neutralComplexOperator_on_test u v hu hv hsu hsv]
  simp [complex_inner_decomposition, hU, hV]

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialFormCore -/

/-! The actual neutral form graph is generated by the dense smooth
forcing tests. Convergence of the true form energies upgrades L²
convergence to form-graph convergence. -/

noncomputable section
open Set Filter
open UV.CollarEigenmode UV.ExpandedRadialOperator
open scoped InnerProductSpace Topology

namespace UV.ExpandedNeutralRadial

def neutralOperatorFormParam :
    ComplexRadialL2 →L[ℂ] (ComplexRadialL2 × ComplexRadialL2) :=
  (neutralComplexGreen).prod (neutralGreenSquareRoot)

theorem neutralOperatorFormParam_apply (f : ComplexRadialL2) :
    neutralOperatorFormParam f = (neutralComplexGreen f, neutralGreenSquareRoot f) := rfl

theorem neutralFormGraph_eq_closure_operator_range :
    closure (Set.range (neutralOperatorFormParam)) =
      ((neutralFormDerivative).graph : Set (ComplexRadialL2 × ComplexRadialL2)) := by
  have hD : DenseRange (neutralGreenSquareRoot) := neutralFormDerivative_dense_domain
  calc
    _ = {p : ComplexRadialL2 × ComplexRadialL2 | neutralGreenSquareRoot p.2 = p.1} := by
      change closure (Set.range (fun f => (neutralComplexGreen f, neutralGreenSquareRoot f))) = _
      simpa only [neutralGreenSquareRoot_sq_apply] using closure_square_graph (neutralGreenSquareRoot) hD
    _ = _ := by
      ext p
      exact (mem_inverse_graph_iff (neutralGreenSquareRoot) (neutralGreenSquareRoot_injective) p).symm

/-- It suffices to approximate Green images of genuine smooth forcing
tests. Their form graph points already generate the entire closed form. -/
theorem neutralFormGraph_eq_closure_smooth_forcing :
    closure ((neutralOperatorFormParam) '' complexRadialTests) =
      ((neutralFormDerivative).graph : Set (ComplexRadialL2 × ComplexRadialL2)) := by
  apply subset_antisymm
  · exact (closure_mono (image_subset_range _ _)).trans
      (neutralFormGraph_eq_closure_operator_range).le
  · rw [← neutralFormGraph_eq_closure_operator_range]
    apply closure_minimal _ isClosed_closure
    rintro p ⟨f, rfl⟩
    exact mem_closure_image (neutralOperatorFormParam).continuous.continuousAt
      (complexRadialTests_dense f)

theorem neutralFormDerivative_tendsto_of_energy {ι : Type*} {l : Filter ι}
     (v : ι → (neutralFormDerivative).domain)
    (u : (neutralComplexOperator).domain)
    (hL : Tendsto (fun i => (v i : ComplexRadialL2)) l (𝓝 (u : ComplexRadialL2)))
    (hE : Tendsto (fun i => (neutralForm (v i) (v i)).re) l
      (𝓝 (neutralForm (neutralOperator_formVector u) (neutralOperator_formVector u)).re)) :
    Tendsto (fun i => neutralFormDerivative (v i)) l
      (𝓝 (neutralFormDerivative (neutralOperator_formVector u))) := by
  let U := neutralOperator_formVector u
  have hC : Continuous (fun w : ComplexRadialL2 => (⟪neutralComplexOperator u, w⟫_ℂ).re) := by
    fun_prop
  have hcross := hC.continuousAt.tendsto.comp hL
  have heq : (⟪neutralComplexOperator u, (u : ComplexRadialL2)⟫_ℂ).re =
      (neutralForm U U).re :=
    congrArg Complex.re (neutralForm_represents_operator u U).symm
  have hsq (i : ι) : ‖neutralFormDerivative (v i) - neutralFormDerivative U‖^2 =
      (neutralForm (v i) (v i)).re -
        2*(⟪neutralComplexOperator u, (v i : ComplexRadialL2)⟫_ℂ).re +
          (neutralForm U U).re := by
    rw [norm_sub_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (neutralFormDerivative (v i)),
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (neutralFormDerivative U),
      inner_re_symm (𝕜 := ℂ) (neutralFormDerivative (v i)) (neutralFormDerivative U)]
    change (neutralForm (v i) (v i)).re - 2*(neutralForm U (v i)).re +
      (neutralForm U U).re = _
    rw [neutralForm_represents_operator u (v i)]
  have hnorm : Tendsto (fun i => ‖neutralFormDerivative (v i) - neutralFormDerivative U‖^2)
      l (𝓝 (0 : ℝ)) := by
    have h := (hE.sub (hcross.const_mul 2)).add
      (tendsto_const_nhds (x := (neutralForm U U).re))
    convert h using 1
    · exact funext hsq
    · congr 1
      rw [heq]
      ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialFriedrichs -/

/-! The neutral closed form is the closure of the actual smooth interior
Dirichlet form. The approximants are explicit cutoffs of genuine Green
images, with both L² and singular-energy convergence proved. -/

noncomputable section
open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ContDiff InnerProductSpace Topology

namespace UV.ExpandedNeutralRadial

def neutralCutoffGreenTest (f : radialTests) (n : ℕ) : radialTests :=
  ⟨fun r => radialCutoff ((n : ℝ) + 1) r * neutralResponse (radialTestEmbedding f) r,
    cutoff_smooth (neutralResponse_smooth_interior f f.property.1)
      (radialCutoff_smooth _) (radialCutoff_tsupport (by positivity)),
    tsupport_mul_subset_left.trans (radialCutoff_tsupport (by positivity))⟩

theorem neutral_cutoff_scale_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem neutralCutoffGreenTest_l2_tendsto (f : radialTests) :
    Tendsto (fun n => radialTestEmbedding (neutralCutoffGreenTest f n)) atTop
      (𝓝 (neutralGreenOperator (radialTestEmbedding f))) := by
  have h := (cutoff_l2_tendsto (neutralResponse (radialTestEmbedding f))
    (neutralResponse_continuous _)).comp neutral_cutoff_scale_tendsto
  rw [neutralResponse_realization (radialTestEmbedding f)] at h
  exact h

theorem neutralCutoffGreenTest_energy_tendsto (f : radialTests) :
    Tendsto (fun n => radialEnergy 0 (neutralCutoffGreenTest f n)) atTop
      (𝓝 (radialEnergy 0 (neutralResponse (radialTestEmbedding f)))) := by
  obtain ⟨M, hM, hg, hleft, hright⟩ :=
    neutralForcing_endpoint_bounds f f.property.1.continuous f.property.2
  have h := (cutoff_energy_tendsto 0 _ _ hM
    (neutralResponse_smooth_interior f f.property.1)
    (fun r hr => (neutralResponse_differential_equation f f.property.1.continuous (r := r) hr).1)
    hg hleft hright (neutralForcing_potential_integrable f f.property.1.continuous f.property.2)).comp
      neutral_cutoff_scale_tendsto
  simpa only [neutralCutoffGreenTest, Function.comp_def] using h

def neutralComplexTestOperator (u v : radialTests) :
    (neutralComplexOperator).domain :=
  ⟨complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v),
    neutral_complex_test_mem u v u.property.1 v.property.1 u.property.2 v.property.2⟩

def neutralComplexTestForm (u v : radialTests) :
    (neutralFormDerivative).domain :=
  neutralOperator_formVector (neutralComplexTestOperator u v)

theorem neutralComplexTestForm_coe (u v : radialTests) :
    (neutralComplexTestForm u v : ComplexRadialL2) =
      complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v) := rfl

theorem neutralComplexTestForm_energy (u v : radialTests) :
    (neutralForm (neutralComplexTestForm u v) (neutralComplexTestForm u v)).re =
      radialEnergy 0 u + radialEnergy 0 v := by
  rw [neutralComplexTestForm, neutralForm_represents_operator]
  exact neutralComplexOperator_test_energy u v
    u.property.1 v.property.1 u.property.2 v.property.2

def smoothNeutralFormGraph :
    Set (ComplexRadialL2 × ComplexRadialL2) :=
  {p | p ∈ (neutralFormDerivative).graph ∧ p.1 ∈ complexRadialTests}

theorem neutralComplexTestForm_graph_mem (u v : radialTests) :
    ((neutralComplexTestForm u v : ComplexRadialL2),
      neutralFormDerivative (neutralComplexTestForm u v)) ∈ smoothNeutralFormGraph := by
  refine ⟨?_, ⟨u, v, rfl⟩⟩
  rw [LinearPMap.mem_graph_iff]
  exact ⟨neutralComplexTestForm u v, rfl, rfl⟩

theorem neutral_complex_forcing_form_energy (u v : radialTests) :
    let f := complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)
    let U := rangeVector (neutralComplexGreen) f
    (neutralForm (neutralOperator_formVector U) (neutralOperator_formVector U)).re =
      radialEnergy 0 (neutralResponse (radialTestEmbedding u)) +
        radialEnergy 0 (neutralResponse (radialTestEmbedding v)) := by
  dsimp only
  rw [neutralForm_represents_operator, neutralComplexOperator_green]
  change (⟪complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v),
    neutralComplexGreen (complexEmbed (radialTestEmbedding u) +
      Complex.I • complexEmbed (radialTestEmbedding v))⟫_ℂ).re = _
  rw [complex_inner_decomposition]
  simp only [realPart_neutralComplexGreen, imagPart_neutralComplexGreen, map_add,
    realPart_complexEmbed, imagPart_complexEmbed, realPart_I_smul, imagPart_I_smul,
    neg_zero, map_zero, add_zero, zero_add, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  exact congrArg₂ (· + ·)
    (neutralForcing_energy u u.property.1.continuous u.property.2).symm
    (neutralForcing_energy v v.property.1.continuous v.property.2).symm

theorem neutral_smooth_forcing_graph_mem_closure (u v : radialTests) :
    neutralOperatorFormParam
      (complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)) ∈
        closure (smoothNeutralFormGraph) := by
  let f := complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)
  let U : (neutralComplexOperator).domain := rangeVector (neutralComplexGreen) f
  let w : ℕ → (neutralFormDerivative).domain := fun n =>
    neutralComplexTestForm (neutralCutoffGreenTest u n) (neutralCutoffGreenTest v n)
  have hL : Tendsto (fun n => (w n : ComplexRadialL2)) atTop (𝓝 (U : ComplexRadialL2)) := by
    have hu := complexEmbed.continuous.continuousAt.tendsto.comp (neutralCutoffGreenTest_l2_tendsto u)
    have hv := complexEmbed.continuous.continuousAt.tendsto.comp (neutralCutoffGreenTest_l2_tendsto v)
    simpa only [w, neutralComplexTestForm_coe, U, rangeVector, f, map_add, map_smul,
      neutralComplexGreen_complexEmbed, Function.comp_def] using hu.add (hv.const_smul Complex.I)
  have hE : Tendsto (fun n => (neutralForm (w n) (w n)).re) atTop
      (𝓝 (neutralForm (neutralOperator_formVector U) (neutralOperator_formVector U)).re) := by
    have h := (neutralCutoffGreenTest_energy_tendsto u).add (neutralCutoffGreenTest_energy_tendsto v)
    simpa only [w, neutralComplexTestForm_energy, U, f, neutral_complex_forcing_form_energy] using h
  have hD := neutralFormDerivative_tendsto_of_energy w U hL hE
  have hpair := hL.prodMk_nhds hD
  have hAU : neutralComplexOperator U = f := neutralComplexOperator_green f
  have hlim : Tendsto (fun n => ((w n : ComplexRadialL2), neutralFormDerivative (w n)))
      atTop (𝓝 (neutralOperatorFormParam f)) := by
    rw [neutralFormDerivative_operator, hAU] at hpair
    exact hpair
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => neutralComplexTestForm_graph_mem _ _)

/-- The closed radial form is exactly the closure of the actual smooth
interior test form. Together with `neutralComplexTestForm_energy` and the two
representation theorems, this identifies the constructed self-adjoint
operator with the singular Dirichlet Friedrichs realization. -/
theorem neutral_friedrichs_form_core :
    closure (smoothNeutralFormGraph) =
      ((neutralFormDerivative).graph : Set (ComplexRadialL2 × ComplexRadialL2)) := by
  apply subset_antisymm
  · exact closure_minimal (fun _ h => h.1) (neutralFormDerivative_closed)
  · rw [← neutralFormGraph_eq_closure_smooth_forcing]
    apply closure_minimal _ isClosed_closure
    rintro p ⟨f, ⟨u, v, rfl⟩, rfl⟩
    exact neutral_smooth_forcing_graph_mem_closure u v

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialSpectralBasis -/

/-! The genuine neutral Green basis diagonalizes the actual complex
operator, and its singular form energy has the exact spectral expansion. -/

noncomputable section
open Set
open UV.CollarEigenmode UV.ExpandedRadialOperator
open scoped InnerProductSpace ComplexConjugate

namespace UV.ExpandedNeutralRadial

theorem neutralComplexGreen_basis {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (i : ι) :
    neutralComplexGreen (complexRadialBasis b i) =
      (e i : ℂ) • complexRadialBasis b i := by
  rw [complexRadialBasis_apply, neutralComplexGreen_complexEmbed, he, map_smul]
  simp only [Complex.coe_smul]

theorem neutralComplexOperator_eigenbasis :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ),
      (∀ i, 0 < e i) ∧
      (∀ i, neutralComplexGreen (b i) = (e i : ℂ) • b i) ∧
      ∀ i, ∃ h : b i ∈ (neutralComplexOperator).domain,
        neutralComplexOperator ⟨b i, h⟩ = ((e i)⁻¹ : ℝ) • b i := by
  obtain ⟨ι, b, e, hp, he, _⟩ := neutralOperator_eigenbasis
  have hce := neutralComplexGreen_basis b e he
  refine ⟨ι, complexRadialBasis b, e, hp, hce, ?_⟩
  intro i
  have hn : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hp i))
  have hm := eigenvector_mem_domain (neutralComplexGreen) (neutralComplexGreen_injective) hn (hce i)
  refine ⟨hm, ?_⟩
  have h := inverse_eigenvector (neutralComplexGreen) (neutralComplexGreen_injective) hn (hce i) hm
  simpa only [← Complex.ofReal_inv, Complex.coe_smul] using h

theorem neutralComplexGreen_basis_coeff {ι : Type*}
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralComplexGreen (b i) = (e i : ℂ) • b i)
    (f : ComplexRadialL2) (i : ι) :
    b.repr (neutralComplexGreen f) i = (e i : ℂ) * b.repr f i := by
  simp only [b.repr_apply_apply]
  have h := neutralComplexGreen_symmetric (b i) f
  change ⟪neutralComplexGreen (b i), f⟫_ℂ = ⟪b i, neutralComplexGreen f⟫_ℂ at h
  rw [← h, he, inner_smul_left, Complex.conj_ofReal]

theorem neutralComplexOperator_basis_coeff {ι : Type*}
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (hn : ∀ i, e i ≠ 0)
    (he : ∀ i, neutralComplexGreen (b i) = (e i : ℂ) • b i)
    (u : (neutralComplexOperator).domain) (i : ι) :
    b.repr (neutralComplexOperator u) i = (((e i)⁻¹ : ℝ) : ℂ) * b.repr (u : ComplexRadialL2) i := by
  have h := neutralComplexGreen_basis_coeff b e he (neutralComplexOperator u) i
  rw [neutralComplexGreen_operator] at h
  rw [Complex.ofReal_inv, h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hn i)), one_mul]

theorem neutral_operator_form_spectral_energy {ι : Type*}
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (hn : ∀ i, e i ≠ 0)
    (he : ∀ i, neutralComplexGreen (b i) = (e i : ℂ) • b i)
    (u : (neutralComplexOperator).domain) :
    HasSum (fun i => (e i)⁻¹ * ‖b.repr (u : ComplexRadialL2) i‖ ^ 2)
      (neutralForm (neutralOperator_formVector u) (neutralOperator_formVector u)).re := by
  have h := (lp.hasSum_inner (b.repr (neutralComplexOperator u))
    (b.repr (u : ComplexRadialL2))).mapL Complex.reCLM
  rw [b.repr.inner_map_map] at h
  rw [neutralForm_represents_operator]
  convert h using 1
  ext i
  simp only [Complex.reCLM_apply,
    neutralComplexOperator_basis_coeff b e hn he u i]
  change (e i)⁻¹ * ‖b.repr (u : ComplexRadialL2) i‖ ^ 2 =
    (⟪(((e i)⁻¹ : ℝ) : ℂ) • b.repr (u : ComplexRadialL2) i,
      b.repr (u : ComplexRadialL2) i⟫_ℂ).re
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun x : ℝ => (e i)⁻¹ * x)
    (norm_sq_eq_re_inner (𝕜 := ℂ) (b.repr (u : ComplexRadialL2) i))

end UV.ExpandedNeutralRadial

end

/-! ## ExpandedNeutralRadialHeatModes -/

/-! Polynomial tip bounds for the actual neutral Green eigenfunctions.
The first bound comes from the literal kernel row. Substitution into
the explicit Green integral improves it to a quadratic Dirichlet bound,
uniform in the eigenmode up to a power of its actual eigenvalue. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace

namespace UV.ExpandedNeutralRadial

def neutralEigenmode (e : ℝ) (f : RealRadialL2) (r : ℝ) : ℝ :=
  neutralResponse f r / e

theorem neutralEigenmode_continuous (e : ℝ) (f : RealRadialL2) :
    Continuous (neutralEigenmode e f) := (neutralResponse_continuous f).div_const e

theorem neutralEigenmode_dirichlet (e : ℝ) (f : RealRadialL2) :
    neutralEigenmode e f 0 = 0 ∧ neutralEigenmode e f 1 = 0 := by
  obtain ⟨h0, h1⟩ := neutralResponse_dirichlet f
  simp only [neutralEigenmode, h0, h1, zero_div, and_self]

theorem neutralEigenmode_coe {e : ℝ} (he : e ≠ 0) (f : RealRadialL2)
    (hef : neutralGreenOperator f = e • f) :
    ∀ᵐ r ∂radialMeasure, f r = neutralEigenmode e f r := by
  filter_upwards [neutralGreenOperator_coe f, Lp.coeFn_smul e f] with r hr hs
  rw [hef, hs, Pi.smul_apply, smul_eq_mul] at hr
  exact (eq_div_iff he).mpr ((mul_comm ..).trans hr)

theorem neutralEigenmode_green {e : ℝ} (he : e ≠ 0) (f : RealRadialL2)
    (hef : neutralGreenOperator f = e • f) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    neutralEigenmode e f r = neutralGreenApplied (neutralEigenmode e f) r / e := by
  exact congrArg (fun x : ℝ => x / e)
    (neutralResponse_at_continuous f _ (neutralEigenmode_continuous e f)
      (neutralEigenmode_coe he f hef) hr)

def neutralGreenRow (r : ℝ) : RealRadialL2 :=
  ExpandedBoundedRadialKernel.kernelRow neutralKernel 1
    neutralKernel_measurable neutralKernel_bound r

theorem neutralGreenRow_pair (r : ℝ) (f : RealRadialL2) :
    ⟪neutralGreenRow r, f⟫_ℝ = neutralResponse f r :=
  ExpandedBoundedRadialKernel.kernelRow_pair neutralKernel 1
    neutralKernel_measurable neutralKernel_bound r f

theorem neutralGreenRow_tip_norm_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ‖neutralGreenRow r‖ ≤ B * r := by
  let one := regularRadial (fun _ : ℝ => (1 : ℝ)) continuous_const
  refine ⟨‖one‖ / 3, by positivity, ?_⟩
  intro r hr
  have hrow : ‖neutralGreenRow r‖ ≤ (r / 3) * ‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ExpandedBoundedRadialKernel.kernelRow_coe neutralKernel 1
      neutralKernel_measurable neutralKernel_bound r,
      regularRadial_coe (fun _ : ℝ => (1 : ℝ)) continuous_const] with s hs h1
    simpa only [neutralGreenRow, one, hs, h1, norm_one, mul_one] using neutralKernel_tip_bound hr s
  exact hrow.trans_eq (by ring)

theorem neutralResponse_linear_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : RealRadialL2) (r : ℝ), r ∈ Ioc (0 : ℝ) 1 →
      |neutralResponse f r| ≤ B * ‖f‖ * r := by
  obtain ⟨B, hB, hrow⟩ := neutralGreenRow_tip_norm_bound
  refine ⟨B, hB, ?_⟩
  intro f r hr
  rw [← neutralGreenRow_pair]
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hrow r hr) (norm_nonneg _))).trans_eq (by ring)

theorem neutralEigenmode_linear_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : ℝ) (f : RealRadialL2), 0 < e → ‖f‖ = 1 →
      ∀ r ∈ Ioc (0 : ℝ) 1, |neutralEigenmode e f r| ≤ B * e⁻¹ * r := by
  obtain ⟨B, hB, hresp⟩ := neutralResponse_linear_bound
  refine ⟨B, hB, ?_⟩
  intro e f he hf r hr
  have h : |neutralResponse f r| ≤ B * r := by simpa only [hf, mul_one] using hresp f r hr
  change |neutralResponse f r / e| ≤ _
  rw [abs_div, abs_of_pos he, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr he.le)).trans_eq (by ring)

private theorem neutralRight_bounds {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ neutralRight s ∧ neutralRight s ≤ s⁻¹ := by
  have hsq : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hinv : 1 ≤ s⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hs.1]
    simpa using hs.2
  dsimp only [neutralRight]
  constructor
  · linarith
  · exact sub_le_self _ (sq_nonneg _)

theorem neutralGreenApplied_quadratic_bound (u : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ s ∈ Ioc (0 : ℝ) 1, |u s| ≤ B * s)
    {r : ℝ} (hr : r ∈ Ioo 0 1) : |neutralGreenApplied u r| ≤ B * r ^ 2 := by
  have hA : |∫ s in (0 : ℝ)..r, neutralLeft s * u s| ≤ B * r ^ 4 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := r) (C := B * r ^ 3) (f := fun s => neutralLeft s * u s) (by
        intro s hs
        rw [uIoc_of_le hr.1.le] at hs
        rw [Real.norm_eq_abs, abs_mul, show |neutralLeft s| = s ^ 2 from abs_of_nonneg (sq_nonneg _)]
        calc
          _ ≤ s ^ 2 * (B * s) := mul_le_mul_of_nonneg_left
            (hu s ⟨hs.1, hs.2.trans hr.2.le⟩) (sq_nonneg _)
          _ = B * s ^ 3 := by ring
          _ ≤ B * r ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hs.1.le hs.2 3) hB)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hr.1,
      show B * r ^ 3 * r = B * r ^ 4 by ring] using h
  have hD : |∫ s in r..(1 : ℝ), neutralRight s * u s| ≤ B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := r) (b := (1 : ℝ)) (C := B) (f := fun s => neutralRight s * u s) (by
        intro s hs
        rw [uIoc_of_le hr.2.le] at hs
        have hs0 : 0 < s := hr.1.trans hs.1
        obtain ⟨h0, h1⟩ := neutralRight_bounds ⟨hs0, hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        calc
          _ ≤ s⁻¹ * (B * s) := mul_le_mul h1 (hu s ⟨hs0, hs.2⟩)
            (abs_nonneg _) (inv_nonneg.mpr hs0.le)
          _ = B := by field_simp)
    have habs : |(1 : ℝ) - r| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hr.2)]; linarith [hr.1]
    have hh : |∫ s in r..(1 : ℝ), neutralRight s * u s| ≤ B * |1 - r| := by
      simpa only [Real.norm_eq_abs] using h
    exact hh.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hB)
  obtain ⟨hR0, hR1⟩ := neutralRight_bounds ⟨hr.1, hr.2.le⟩
  unfold neutralGreenApplied
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0 : ℝ) ≤ 3)).trans
  rw [abs_mul, abs_of_nonneg hR0, abs_mul,
    show |neutralLeft r| = r ^ 2 from abs_of_nonneg (sq_nonneg _)]
  have h1 : neutralRight r * |∫ s in (0 : ℝ)..r, neutralLeft s * u s| ≤
      r⁻¹ * (B * r ^ 4) := mul_le_mul hR1 hA (abs_nonneg _) (inv_nonneg.mpr hr.1.le)
  have h2 : r ^ 2 * |∫ s in r..(1 : ℝ), neutralRight s * u s| ≤ r ^ 2 * B :=
    mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  have hc : r⁻¹ * (B * r ^ 4) = B * r ^ 3 := by field_simp
  rw [hc] at h1
  have hpow : B * r ^ 3 ≤ B * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hr.2.le (mul_nonneg hB (sq_nonneg r))
    nlinarith only [h]
  have hnon : 0 ≤ B * r ^ 2 := mul_nonneg hB (sq_nonneg _)
  linarith

theorem neutralEigenmode_quadratic_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : ℝ) (f : RealRadialL2),
      0 < e → ‖f‖ = 1 → neutralGreenOperator f = e • f →
      ∀ r ∈ Ioo (0 : ℝ) 1, |neutralEigenmode e f r| ≤ B * (e⁻¹) ^ 2 * r ^ 2 := by
  obtain ⟨B, hB, hlin⟩ := neutralEigenmode_linear_bound
  refine ⟨B, hB, ?_⟩
  intro e f he hf hef r hr
  rw [neutralEigenmode_green he.ne' f hef hr, abs_div, abs_of_pos he, div_eq_mul_inv]
  have h := neutralGreenApplied_quadratic_bound (neutralEigenmode e f)
    (mul_nonneg hB (inv_nonneg.mpr he.le)) (hlin e f he hf) hr
  exact (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr he.le)).trans_eq (by ring)

/-- Applying the actual Green operator once more to a Green row gives
quadratic tip decay in L². This controls long-time heat tails directly
by a bounded spectral multiplier and Cauchy--Schwarz. -/
theorem neutralGreen_squared_row_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖neutralGreenOperator (neutralGreenRow r)‖ ≤ B * r ^ 2 := by
  obtain ⟨B, hB, hlin⟩ := neutralResponse_linear_bound
  refine ⟨B, hB, ?_⟩
  intro r hr
  have hpair (f : RealRadialL2) :
      |⟪neutralGreenOperator (neutralGreenRow r), f⟫_ℝ| ≤ B * ‖f‖ * r ^ 2 := by
    have hs := neutralGreenOperator_symmetric (neutralGreenRow r) f
    change ⟪neutralGreenOperator (neutralGreenRow r), f⟫_ℝ =
      ⟪neutralGreenRow r, neutralGreenOperator f⟫_ℝ at hs
    rw [hs, neutralGreenRow_pair,
      neutralResponse_at_continuous (neutralGreenOperator f) (neutralResponse f)
        (neutralResponse_continuous f) (neutralGreenOperator_coe f) hr]
    exact neutralGreenApplied_quadratic_bound (neutralResponse f)
      (mul_nonneg hB (norm_nonneg f)) (fun s hs => hlin f s hs) hr
  let v := neutralGreenOperator (neutralGreenRow r)
  have h := hpair v
  change |⟪v, v⟫_ℝ| ≤ B * ‖v‖ * r ^ 2 at h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  by_cases hv : ‖v‖ = 0
  · rw [show neutralGreenOperator (neutralGreenRow r) = v from rfl, hv]
    exact mul_nonneg hB (sq_nonneg _)
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    apply (mul_le_mul_iff_right₀ hp).mp
    change ‖v‖ * ‖v‖ ≤ ‖v‖ * (B * r ^ 2)
    nlinarith only [h]

end UV.ExpandedNeutralRadial

end
