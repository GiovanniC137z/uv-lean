import UV.NeutralTipRadialForm
import UV.ChargedComplexRadial
import UV.NeutralTipDuhamelColumn
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Complexification of the actual neutral Friedrichs form. Its free
positive-time transfer preserves the normalized ground state after
the ground-energy factor is removed. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open MeasureTheory Set Filter Real
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
open private UV.SeamResummed.split_column UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw

private theorem lift_coordinates (f : RealRadialL2) :
    radialRealPart (radialComplexLift f)=f ∧ radialImagPart (radialComplexLift f)=0 := by
  constructor <;> apply Lp.ext
  · filter_upwards [Complex.reCLM.coeFn_compLpL (radialComplexLift f),Complex.ofRealCLM.coeFn_compLpL f] with x hr hf
    change radialRealPart (radialComplexLift f) x = (radialComplexLift f x).re at hr
    change radialComplexLift f x=(f x:ℂ) at hf
    rw [hr,hf,Complex.ofReal_re]
  · filter_upwards [Complex.imCLM.coeFn_compLpL (radialComplexLift f),Complex.ofRealCLM.coeFn_compLpL f,
      Lp.coeFn_zero ℂ 2 radialMeasure, Lp.coeFn_zero ℝ 2 radialMeasure] with x hi hf _ h0
    change radialImagPart (radialComplexLift f) x=(radialComplexLift f x).im at hi
    change radialComplexLift f x=(f x:ℂ) at hf
    rw [hi,hf,Complex.ofReal_im,h0,Pi.zero_apply]

private theorem mul_I_coordinates (f : RadialL2) :
    radialRealPart (Complex.I • f)= -radialImagPart f ∧ radialImagPart (Complex.I • f)=radialRealPart f := by
  constructor <;> apply Lp.ext
  · filter_upwards [Lp.coeFn_smul Complex.I f,Complex.reCLM.coeFn_compLpL (Complex.I • f),
      Complex.imCLM.coeFn_compLpL f,Lp.coeFn_neg (radialImagPart f)] with x h1 h2 h3 h4
    change radialRealPart (Complex.I • f) x=((Complex.I • f) x).re at h2
    change radialImagPart f x=(f x).im at h3
    rw [h2,h4,h1,Pi.smul_apply,smul_eq_mul,Complex.I_mul_re,Pi.neg_apply,h3]
  · filter_upwards [Lp.coeFn_smul Complex.I f,Complex.imCLM.coeFn_compLpL (Complex.I • f),
      Complex.reCLM.coeFn_compLpL f] with x h1 h2 h3
    change radialImagPart (Complex.I • f) x=((Complex.I • f) x).im at h2
    change radialRealPart f x=(f x).re at h3
    rw [h2,h1,Pi.smul_apply,smul_eq_mul,Complex.I_mul_im,h3]

private def extensionReal (A : RealRadialL2→L[ℝ]RealRadialL2) : RadialL2→L[ℝ]RadialL2 :=
  (radialComplexLift.comp (A.comp radialRealPart)) +
    (((Complex.I • (1:RadialL2→L[ℂ]RadialL2)).restrictScalars ℝ).comp
      (radialComplexLift.comp (A.comp radialImagPart)))

private theorem extension_real_apply (A : RealRadialL2→L[ℝ]RealRadialL2) (f : RadialL2) :
    extensionReal A f = radialComplexLift (A (radialRealPart f))+Complex.I • radialComplexLift (A (radialImagPart f)) := by rfl

/-- Continuous complex-linear extension of a real radial operator. -/
def neutralComplexExtension (A : RealRadialL2→L[ℝ]RealRadialL2) : RadialL2→L[ℂ]RadialL2 := by
  let E := extensionReal A
  have ei (f : RadialL2) : E (Complex.I • f)=Complex.I • E f := by
    rw [show E=extensionReal A from rfl,extension_real_apply,extension_real_apply,(mul_I_coordinates f).1,
      (mul_I_coordinates f).2,map_neg,map_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm]
  let L : RadialL2→ₗ[ℂ]RadialL2 :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun a f => by
        rw [RingHom.id_apply,←Complex.re_add_im a,add_smul,mul_smul,E.map_add]
        rw [add_smul,mul_smul]
        change E (a.re • f)+E (a.im • (Complex.I • f)) = a.re • E f+a.im • (Complex.I • E f)
        rw [E.map_smul,E.map_smul,ei] }
  exact L.mkContinuous ‖E‖ (E.le_opNorm)

theorem neutral_complex_extension_lift (A : RealRadialL2→L[ℝ]RealRadialL2) (f : RealRadialL2) :
    neutralComplexExtension A (radialComplexLift f)=radialComplexLift (A f) := by
  change extensionReal A (radialComplexLift f)=_
  rw [extension_real_apply,(lift_coordinates f).1,(lift_coordinates f).2,map_zero,map_zero,smul_zero,add_zero]

theorem neutral_complex_adjoint_lift (A : RealRadialL2→L[ℝ]RealRadialL2) (f : RealRadialL2) :
    (neutralComplexExtension A).adjoint (radialComplexLift f)=radialComplexLift (A.adjoint f) := by
  apply ext_inner_left ℂ
  intro g
  conv_lhs => rw [←radial_complex_decompose g]
  conv_rhs => rw [←radial_complex_decompose g]
  simp only [(neutralComplexExtension A).adjoint_inner_right,map_add,map_smul,neutral_complex_extension_lift,
    inner_add_left,inner_smul_left,radial_complex_inner,A.adjoint_inner_right]

def complexNeutralGreen : RadialL2 →L[ℂ] RadialL2 :=
  let U := neutralComplexExtension neutralVolterra
  U ∘L U.adjoint

theorem complex_neutral_green_isPositive : complexNeutralGreen.IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint _

theorem complex_neutral_green_lift (f : RealRadialL2) :
    complexNeutralGreen (radialComplexLift f)=radialComplexLift (neutralRadialGreenOperator f) := by
  simp only [complexNeutralGreen,neutralRadialGreenOperator,ContinuousLinearMap.comp_apply,
    neutral_complex_adjoint_lift,neutral_complex_extension_lift]

def neutralRegularMode : RealRadialL2 :=
  regularRadial (neutralEigenfunction neutralFrequency) (continuous_neutral_eigenfunction _)

theorem neutral_radial_ground_inverse :
    neutralRadialGreenOperator neutralRegularMode=(neutralFrequency^2)⁻¹ • neutralRegularMode := by
  let k := neutralFrequency
  let u := neutralEigenfunction k
  let E := k^2
  have h := neutral_first_regular_mode
  have ke : 0<E := sq_pos_of_pos (pi_pos.trans h.1.1)
  let cu := UV.OpticalPairVolume.smooth_neutral_mode k
  have cut := (contDiff_infty_iff_deriv.mp cu).2
  apply Lp.ext
  have on : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  filter_upwards [radial_green_operator_apply neutralRegularMode,
    Lp.coeFn_smul (E⁻¹) neutralRegularMode,regularRadial_coe u cu.continuous,on] with r he hs hrep hr
  change neutralRadialGreenOperator neutralRegularMode r=(E⁻¹ • neutralRegularMode) r
  rw [he,hs,Pi.smul_apply,smul_eq_mul,show neutralRegularMode r=u r from hrep]
  have read : (∫ s,neutralGreen r s*neutralRegularMode s ∂radialMeasure)=∫ s,neutralGreen r s*u s ∂radialMeasure :=
    integral_congr_ae ((regularRadial_coe u cu.continuous).mono fun s hs => congrArg (neutralGreen r s * ·) hs)
  rw [read,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have sol := neutral_green_solves (fun x => (cu.differentiable (by simp) x).hasDerivAt)
    (fun x => (cut.differentiable (by simp) x).hasDerivAt)
    (continuous_const.mul cu.continuous) h.2.2.1 h.2.2.2.2 hr
  have eqn : (∫ s in (0:ℝ)..1,neutralGreen r s*(E*u s)) =
      E*(∫ s in (0:ℝ)..1,neutralGreen r s*u s) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have ss : (∫ s in (0:ℝ)..1,neutralGreen r s*(E*u s))=u r := sol
  rw [eqn] at ss
  rw [←ss,←mul_assoc,inv_mul_cancel₀ ke.ne',one_mul]

/-- Actual fixed-time free transfer in the inverse-energy representation. -/
def neutralFriedrichsHeat (t : ℝ) : RadialL2→L[ℂ]RadialL2 :=
  cfc (inverseHeat t) complexNeutralGreen

theorem neutral_ground_fixed_time {t : ℝ} (ht : 0<t) :
    neutralFriedrichsHeat t (radialComplexLift neutralRegularMode) =
      exp (-(t*neutralFrequency^2)) • radialComplexLift neutralRegularMode := by
  let v := radialComplexLift neutralRegularMode
  let a := (neutralFrequency^2)⁻¹
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have eig : complexNeutralGreen v=a • v := by rw [complex_neutral_green_lift,neutral_radial_ground_inverse,map_smul]
  have ap : 0<a := inv_pos.mpr (sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1))
  have h := UV.SeamResummed.split_column complexNeutralGreen sa (UV.SeamResummed.heat_diff t) a v
  rw [eig,sub_self,map_zero,sub_eq_zero] at h
  rw [inverseHeat_positive_energy ap ht] at h
  change neutralFriedrichsHeat t v=_
  simpa only [neutralFriedrichsHeat,a,div_inv_eq_mul,neg_mul] using h



theorem neutral_friedrichs_heat_selfAdjoint (t : ℝ) : IsSelfAdjoint (neutralFriedrichsHeat t) :=
  cfc_predicate _ _

/-- The inverse-energy formula defines the heat semigroup on the same
radial Hilbert space as the kinetic form. -/
theorem neutral_friedrichs_heat_semigroup {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    neutralFriedrichsHeat (t+s)=neutralFriedrichsHeat t*neutralFriedrichsHeat s := by
  unfold neutralFriedrichsHeat
  rw [←cfc_mul (inverseHeat t) (inverseHeat s) complexNeutralGreen
    (UV.SeamResummed.heat_diff t).continuous.continuousOn (UV.SeamResummed.heat_diff s).continuous.continuousOn]
  apply cfc_congr
  intro x hx
  have ge := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx
  rcases eq_or_lt_of_le ge with e|e
  · subst x
    simp [inverseHeat,expNegInvGlue.zero]
  · rw [inverseHeat_positive_energy e (add_pos ht hs)]
    change exp (-(t+s)/x)=inverseHeat t x*inverseHeat s x
    rw [inverseHeat_positive_energy e ht,inverseHeat_positive_energy e hs,←exp_add]
    congr 1
    ring

open UV.OpticalCurrentCone UV.NeutralTipCharge

private def groundNormalizer := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)

def neutralPreparedMode : RadialL2 :=
  (groundNormalizer⁻¹ : ℝ) • radialComplexLift neutralRegularMode

theorem neutral_prepared_mode_coe :
    (neutralPreparedMode:ℝ→ℂ) =ᵐ[radialMeasure] fun r => ((r^2*neutralProfile r:ℝ):ℂ) := by
  let v := radialComplexLift neutralRegularMode
  have on : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  filter_upwards [Lp.coeFn_smul (groundNormalizer⁻¹ : ℝ) v,
    Complex.ofRealCLM.coeFn_compLpL neutralRegularMode,
    regularRadial_coe (neutralEigenfunction neutralFrequency) (continuous_neutral_eigenfunction _),on] with r h1 h2 h3 rpos
  change ((groundNormalizer⁻¹ : ℝ) • v) r=_
  change v r=(neutralRegularMode r:ℂ) at h2
  change neutralRegularMode r=neutralEigenfunction neutralFrequency r at h3
  rw [h1,Pi.smul_apply,h2,h3]
  have e : groundNormalizer⁻¹*neutralEigenfunction neutralFrequency r=r^2*neutralProfile r := by
    let u := neutralEigenfunction neutralFrequency r
    change groundNormalizer⁻¹*u=r^2*((u/r^2)/groundNormalizer)
    have eqn : r^2*(u/r^2)=u := by rw [←mul_div_assoc,mul_div_cancel_left₀ u (pow_ne_zero 2 rpos.1.ne')]
    calc
      _ = (r^2*(u/r^2))*groundNormalizer⁻¹ := by rw [eqn,mul_comm]
      _ = _ := by ring
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
  simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal e

theorem neutral_prepared_mode_unit : ‖neutralPreparedMode‖=1 := by
  have sq : ‖neutralPreparedMode‖^2=1 := by
    suffices ((‖neutralPreparedMode‖:ℝ):ℂ)^2=1 by exact_mod_cast this
    refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) neutralPreparedMode).symm.trans ?_
    rw [L2.inner_def]
    have point : (fun r : ℝ => ⟪neutralPreparedMode r,neutralPreparedMode r⟫) =ᵐ[radialMeasure]
        fun r => ((r^4*neutralProfile r^2:ℝ):ℂ) := by
      filter_upwards [neutral_prepared_mode_coe] with r hr
      rw [hr,RCLike.inner_apply]
      change ((r^2*neutralProfile r:ℝ):ℂ)*conj ((r^2*neutralProfile r:ℝ):ℂ)=_
      rw [Complex.conj_ofReal,←Complex.ofReal_mul]
      congr 1
      ring
    rw [integral_congr_ae point,integral_complex_ofReal,radial_measure_eq_open]
    exact_mod_cast neutral_profile_normalized.2.2.2.2
  nlinarith only [sq,norm_nonneg neutralPreparedMode]

/-- A stationary ground-state matrix element at every positive duration.
The spectral ground-energy factor is canceled on the same prepared mode. -/
theorem neutral_free_ground_stationary {t : ℝ} (ht : 0<t) (f : RadialL2) :
    ⟪neutralPreparedMode,(exp (t*neutralFrequency^2) : ℝ) • neutralFriedrichsHeat t f⟫ =
      ⟪neutralPreparedMode,f⟫ := by
  let H := neutralFriedrichsHeat t
  have hg : H neutralPreparedMode= exp (-(t*neutralFrequency^2)) • neutralPreparedMode := by
    unfold neutralPreparedMode
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
    change _ • neutralFriedrichsHeat t (radialComplexLift neutralRegularMode)=_
    rw [neutral_ground_fixed_time ht,smul_comm]
  have sa : H.adjoint=H := (ContinuousLinearMap.star_eq_adjoint H).symm.trans
    (neutral_friedrichs_heat_selfAdjoint t).star_eq
  change ⟪neutralPreparedMode,(exp (t*neutralFrequency^2) : ℝ) • H f⟫=_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,←ContinuousLinearMap.adjoint_inner_left,sa,hg,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left]
  change ((exp (t*neutralFrequency^2):ℝ):ℂ) *
    (conj ((exp (-(t*neutralFrequency^2)):ℝ):ℂ) * ⟪neutralPreparedMode,f⟫) = _
  rw [Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,←exp_add]
  simp

end UV.OpticalPairVolume
