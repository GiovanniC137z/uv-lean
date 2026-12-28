import UV.ExchangeDepthDavies

/-! Read both exponential marks in the exact normalized two-time ground law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge UV.OpticalCurrentCone ProbabilityTheory
open scoped ENNReal
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  UV.OpticalPairVolume.prepared_weight_measurable UV.OpticalPairVolume.density_row
  UV.OpticalPairVolume.measurable_density_row UV.OpticalPairVolume.transition_density_ae
  UV.OpticalPairVolume.heat_kernel_integrable_mul from UV.NeutralTipGroundKernel
open private UV.OpticalPairVolume.pair_interior UV.OpticalPairVolume.prepared_density
  UV.OpticalPairVolume.Z from UV.NeutralTipHeatIncrement
open private UV.OpticalPairVolume.lift_coordinates from UV.NeutralTipComplexTransfer

abbrev groundU := neutralEigenfunction neutralFrequency
abbrev groundE := neutralFrequency^2
def normSq := UV.OpticalPairVolume.Z
def expWave (b r : ℝ) := exp (b*r)*groundU r
def expLift (b : ℝ) := radialComplexLift (tilt b neutralRegularMode)

theorem normSq_nonneg : 0≤normSq := sq_nonneg _

theorem wave_value (b : ℝ) : (expLift b : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (expWave b r:ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (tilt b neutralRegularMode),tilt_ae b neutralRegularMode,
    regularRadial_coe groundU (continuous_neutral_eigenfunction _)] with r h k g
  refine h.trans (congrArg Complex.ofReal ?_)
  rw [k,show neutralRegularMode r=_ from g]
  rfl

theorem exp_integrable {t : ℝ} (ht : 0<t) (b : ℝ) :
    Integrable (fun x : ℝ×ℝ => exp (b*(x.1-x.2))) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  apply Integrable.of_bound (C:=exp |b|) (by fun_prop)
  filter_upwards [UV.OpticalPairVolume.pair_interior t] with x hx
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
  have le : |x.1-x.2|≤1 := abs_le.mpr (by constructor <;> linarith only [hx.1.1,hx.2.1,hx.1.2,hx.2.2])
  exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_of_le_one_right (abs_nonneg _) le))

theorem heat_row {t : ℝ} (ht : 0<t) (b : ℝ) :
    ∀ᵐ r ∂radialMeasure, radialRealPart (neutralFriedrichsHeat t (expLift b)) r =
      ∫ s,(neutralFriedrichsKernel t r s).re*expWave b s ∂radialMeasure := by
  let v := expLift b
  filter_upwards [neutral_friedrichs_kernel_action ht v,
    Complex.reCLM.coeFn_compLpL (neutralFriedrichsHeat t v)] with r hr h
  rw [show radialRealPart (neutralFriedrichsHeat t (expLift b)) r=(neutralFriedrichsHeat t v r).re from h,
    hr,←RCLike.re_eq_complex_re,←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r v)]
  apply integral_congr_ae
  filter_upwards [wave_value b] with s hv
  rw [show v s=(expWave b s:ℂ) from hv,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem row_exp {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) (b : ℝ) :
    (∫ s,exp (b*s) ∂neutralGroundKernel t r)=
      (exp (t*groundE)/groundU r)*(∫ s,(neutralFriedrichsKernel t r s).re*expWave b s ∂radialMeasure) := by
  rw [UV.OpticalPairVolume.density_row t hr,integral_withDensity_eq_integral_toReal_smul
    (UV.OpticalPairVolume.measurable_density_row t r) ((UV.OpticalPairVolume.transition_density_ae t hr).mono
      fun s hs => hs ▸ ENNReal.ofReal_lt_top) _,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,open_interval] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul]
  unfold neutralGroundTransition expWave
  dsimp only [groundU,groundE]
  ring

theorem ground_pair_read {t : ℝ} (ht : 0<t) (b : ℝ) :
    (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) =
      exp (t*groundE)/normSq * ⟪tilt b neutralRegularMode,
        radialRealPart (neutralFriedrichsHeat t (expLift (-b)))⟫_ℝ := by
  letI := neutral_ground_kernel_markov ht
  rw [neutralGroundPairLaw,Measure.integral_compProd (exp_integrable ht b)]
  change (∫ r,∫ s,exp (b*(r-s)) ∂neutralGroundKernel t r ∂quarticRadiusLaw neutralChargeDensity)=_
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [open_interval,heat_row ht (-b),tilt_ae b neutralRegularMode,
    regularRadial_coe groundU (continuous_neutral_eigenfunction _)] with r hr h h₁ h₂
  simp_rw [show ∀ s,exp (b*(r-s))=exp (b*r)*exp (-b*s) by intro s; rw [←exp_add]; congr 1; ring]
  rw [integral_const_mul,row_exp ht hr,UV.OpticalPairVolume.prepared_density hr,smul_eq_mul,
    RCLike.inner_apply,conj_trivial,h,h₁,show neutralRegularMode r=_ from h₂]
  have ur := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
  dsimp [groundU,groundE,normSq]
  field_simp [ur]

theorem exponential_moment {t : ℝ} (ht : 0<t) (b : ℝ) :
    (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) ≤
      exp (t*groundE)/normSq * (‖neutralRegularMode‖*(exp (2*b^2*t)*‖neutralRegularMode‖)) := by
  rw [ground_pair_read ht]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (exp_nonneg _) normSq_nonneg)
  let f := expLift (-b)
  let g := radialRealPart (neutralFriedrichsHeat t f)
  have e : ⟪tilt b neutralRegularMode,g⟫_ℝ=⟪neutralRegularMode,tilt b g⟫_ℝ := by
    simpa only [zero_add,tilt_zero] using (tilt_pair 0 b neutralRegularMode g).symm
  rw [e]
  apply (real_inner_le_norm ..).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a := davies_heat ht b f
  unfold f expLift at a
  rw [(UV.OpticalPairVolume.lift_coordinates _).1,tilt_inverse] at a
  exact a

end UV.BandExchange
