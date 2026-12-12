import UV.TipFinishTransfer
import UV.NeutralTipCellCoulombForm

/-! Sharp free inverse gap by weighted Schur comparison with the positive
regular mode, then a contraction bound for the full Coulomb inverse. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology

open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen
open private UV.SeamResummed.contraction_inverse from UV.TipFinishTransfer
open private UV.OpticalPairVolume.cell_coulomb_form_positive
  UV.OpticalPairVolume.radialFormInverse from UV.NeutralTipCellCoulombForm
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem weighted_green_ineq {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K)
    (x y : ℝ) :
    ‖2*x*(K*y)‖ ≤ x^2/u*(K*v) + y^2/v*(K*u) := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · field_simp
    nlinarith [mul_nonneg hK.le (sq_nonneg (x*v+y*u))]
  · field_simp
    nlinarith [mul_nonneg hK.le (sq_nonneg (x*v-y*u))]

set_option maxHeartbeats 350000 in
private theorem real_green_bound (f : RealRadialL2) :
    inner ℝ f (neutralRadialGreenOperator f) ≤ (neutralFrequency^2)⁻¹ * inner ℝ f f := by
  let c := (neutralFrequency^2)⁻¹
  let u := neutralRegularMode
  let μ := radialMeasure
  have cp : 0 < c := inv_pos.mpr (sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1))
  have on : ∀ᵐ x ∂radialMeasure, x ∈ Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  have good : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 ∧ 0 < u x := by
    filter_upwards [on, regularRadial_coe _ (continuous_neutral_eigenfunction neutralFrequency)] with x hx he
    refine ⟨hx,?_⟩
    rw [show u x = neutralEigenfunction neutralFrequency x from he]
    exact neutral_first_regular_mode.2.2.2.1 x hx
  have row : ∀ᵐ x ∂μ, (∫ y, neutralGreen x y * u y ∂μ) = c * u x := by
    filter_upwards [radial_green_operator_apply u,Lp.coeFn_smul c u] with x hx hs
    change neutralRadialGreenOperator neutralRegularMode x = _ at hx
    rw [neutral_radial_ground_inverse] at hx
    exact hx.symm.trans hs
  let W : ℝ × ℝ → ℝ := fun p => f p.1 ^ 2 / u p.1 * (neutralGreen p.1 p.2 * u p.2)
  let F : ℝ × ℝ → ℝ := fun p => 2 * f p.1 * (neutralGreen p.1 p.2 * f p.2)
  have mf := (Lp.stronglyMeasurable f).measurable
  have mu := (Lp.stronglyMeasurable u).measurable
  have mk : Measurable (fun p : ℝ × ℝ => neutralGreen p.1 p.2) := by
    unfold neutralGreen UV.OpticalPairVolume.outerSol
    fun_prop
  have mw : Measurable W := ((mf.comp measurable_fst).pow_const 2 |>.div
    (mu.comp measurable_fst)).mul (mk.mul (mu.comp measurable_snd))
  have ws : ∀ᵐ x ∂μ, (∫ y, W (x,y) ∂μ) = c * inner ℝ (f x) (f x) := by
    filter_upwards [good,row] with x hx he
    simp only [W,integral_const_mul,he,RCLike.inner_apply,conj_trivial]
    field_simp [hx.2.ne']
  have iw : Integrable W (μ.prod μ) := by
    apply (integrable_prod_iff mw.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [good,row] with x hx he
      have ir : Integrable (fun y => neutralGreen x y * u y) μ := by
        by_contra bad
        rw [integral_undef bad] at he
        exact (mul_pos cp hx.2).ne he
      exact ir.const_mul (f x ^ 2 / u x)
    · apply ((L2.integrable_inner (𝕜:=ℝ) f f).const_mul c).congr
      filter_upwards [good,ws] with x hx he
      refine he.symm.trans (integral_congr_ae ?_)
      filter_upwards [good] with y hy
      exact (Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg (f x)) hx.2.le)
        (mul_nonneg (neutral_green_positive hx.1 hy.1).1.le hy.2.le))).symm
  have dom : ∀ᵐ p ∂μ.prod μ, ‖F p‖ ≤ W p + W p.swap := by
    have h1 : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioo (0:ℝ) 1 ∧ 0 < u p.1 := Measure.quasiMeasurePreserving_fst.ae good
    have h2 : ∀ᵐ p ∂μ.prod μ, p.2 ∈ Ioo (0:ℝ) 1 ∧ 0 < u p.2 := Measure.quasiMeasurePreserving_snd.ae good
    filter_upwards [h1,h2] with p hx hy
    have hk := neutral_green_positive hx.1 hy.1
    simpa only [F,W,Prod.fst_swap,Prod.snd_swap,←hk.2] using
      weighted_green_ineq hx.2 hy.2 hk.1 (f p.1) (f p.2)
  have iF : Integrable F (μ.prod μ) := by
    have mF : Measurable F := ((measurable_const (a:=(2:ℝ))).mul (mf.comp measurable_fst)).mul
      (mk.mul (mf.comp measurable_snd))
    exact (iw.add iw.swap).mono' mF.aestronglyMeasurable dom
  have eqw : (∫ p,W p ∂μ.prod μ) = c * inner ℝ f f := by
    rw [integral_prod W iw,L2.inner_def,←integral_const_mul]
    exact integral_congr_ae ws
  have eqF : (∫ p,F p ∂μ.prod μ) = 2 * inner ℝ f (neutralRadialGreenOperator f) := by
    rw [integral_prod F iF,L2.inner_def,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [radial_green_operator_apply f] with x hx
    simp only [F,integral_const_mul,RCLike.inner_apply,conj_trivial,hx,μ]
    ring
  have endb := integral_mono_ae iF (iw.add iw.swap) (dom.mono fun p h => (le_abs_self (F p)).trans h)
  simp only [Pi.add_apply] at endb
  rw [eqF,integral_add iw iw.swap,Function.comp_def,integral_prod_swap,eqw] at endb
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp (by rw [two_mul ((neutralFrequency^2)⁻¹ * _)]; exact endb)

private theorem neutral_green_bound (f : RadialL2) :
    (inner ℂ f (complexNeutralGreen f)).re ≤ (neutralFrequency^2)⁻¹ * (inner ℂ f f).re := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, f = radialComplexLift u + Complex.I • radialComplexLift v :=
    ⟨_,_,(radial_complex_decompose f).symm⟩
  simp [complex_neutral_green_lift,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,radial_complex_inner,Complex.mul_re,Complex.mul_im]
  linarith only [real_green_bound u,real_green_bound v]

theorem neutral_volterra_gap : ‖complexNeutralVolterra‖^2 ≤ (neutralFrequency^2)⁻¹ := by
  let c := (neutralFrequency^2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sq_nonneg _)
  have op : ‖complexNeutralVolterra.adjoint‖ ≤ sqrt c := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
    intro f
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,sq_sqrt hc]
    have he := neutral_green_bound f
    change (inner ℂ f (complexNeutralVolterra (complexNeutralVolterra.adjoint f))).re ≤ _ at he
    rw [←complexNeutralVolterra.adjoint_inner_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
    change ((‖complexNeutralVolterra.adjoint f‖ : ℂ) ^ 2).re ≤ c * ((‖f‖ : ℂ) ^ 2).re at he
    simpa only [←Complex.ofReal_pow,Complex.ofReal_re] using he
  rw [ContinuousLinearMap.adjoint.norm_map] at op
  exact (pow_le_pow_left₀ (norm_nonneg _) op 2).trans_eq (sq_sqrt hc)

theorem neutral_cell_inverse_gap (b : CellBasis) (z : Spatial) (e m : ℝ) :
    IsSelfAdjoint (neutralCellCoulombInverse b z e) ∧
    InversePairGap (neutralCellCoulombInverse b z e) (neutralFrequency^2-2*m) m := by
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
    have h1 := neutral_prepared_mode_unit
    rw [h,norm_zero] at h1
    norm_num at h1⟩⟩
  have nn : 0 ≤ neutralCellCoulombForm b z := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (UV.OpticalPairVolume.cell_coulomb_form_positive b z)
  have h := UV.SeamResummed.contraction_inverse (smul_nonneg (sq_nonneg e) nn)
  have pos : 0 ≤ neutralCellCoulombInverse b z e := conjugate_nonneg' h.1 complexNeutralVolterra
  refine ⟨IsSelfAdjoint.of_nonneg pos,fun x hx => ⟨spectrum_nonneg_of_nonneg pos hx,?_⟩⟩
  have bd : ‖neutralCellCoulombInverse b z e‖ ≤ ‖complexNeutralVolterra‖^2 := by
    rw [neutralCellCoulombInverse,UV.OpticalPairVolume.radialFormInverse,sq ‖complexNeutralVolterra‖]
    apply (norm_mul_le ..).trans
    rw [show ‖star complexNeutralVolterra‖ = ‖complexNeutralVolterra‖ from
      ContinuousLinearMap.adjoint.norm_map _]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) h.2)) (norm_nonneg _)
  rw [sub_add_cancel]
  have hE := sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1)
  have bound := (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans (bd.trans neutral_volterra_gap))
  exact (mul_le_mul_of_nonneg_left bound hE.le).trans_eq (mul_inv_cancel₀ hE.ne')

end UV.OpticalPairVolume
