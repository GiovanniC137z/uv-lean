import UV.AxialBridgeDensity

/-! Finiteness of the unnormalised diagonal measure and removal of the ground-state conjugation. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


open private UV.OpticalPairVolume.greenRow UV.OpticalPairVolume.green_row_coe
  UV.OpticalPairVolume.green_row_bound UV.OpticalPairVolume.heatSlope
  UV.OpticalPairVolume.heatRow from UV.NeutralTipHeatKernel

def remove (t : ℝ) := ENNReal.ofReal (exp (-(t*neutralFrequency^2)))
def diagonal (t r : ℝ) := ENNReal.ofReal (neutralFriedrichsKernel t r r).re
def marginal (t : ℝ) := radialMeasure.withDensity (diagonal t)

theorem diagonal_coe (t r : ℝ) :
    diagonal t r=ENNReal.ofReal (‖UV.OpticalPairVolume.heatRow (t/2) r‖^2) := by
  rw [diagonal,neutralFriedrichsKernel]
  exact congrArg ENNReal.ofReal (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

theorem diagonal_density (t : ℝ) (hr : r∈J) :
    rho r*(remove t*D t r r)=diagonal t r := by
  have hp : 0<neutralEigenfunction neutralFrequency r := neutral_first_regular_mode.2.2.2.1 r hr
  rw [D,mul_left_comm,ENNReal.mul_div_cancel (rho_pos hr).ne' (rho_lt r),P_in _ hr hr,
    remove,←ENNReal.ofReal_mul (exp_pos _).le,neutralGroundTransition,mul_div_cancel_right₀ _ hp.ne',
    ←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul,diagonal]

theorem diag_ae (t : ℝ) : AEMeasurable (diagonal t) μ := by
  have hm : Measurable (fun r => D t r r) := (D_m t).comp (measurable_id.prodMk measurable_id)
  exact (rho_m.mul (measurable_const.mul hm)).aemeasurable.congr
    (radial.mono fun _ hr => diagonal_density t hr)

theorem marginal_read (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r,(remove t*D t r r)*f r ∂law) = ∫⁻ r,f r ∂marginal t := by
  have hm : Measurable (fun r => D t r r) := (D_m t).comp (measurable_id.prodMk measurable_id)
  rw [rho_measure,lintegral_withDensity_eq_lintegral_mul _ rho_m
    ((measurable_const.mul hm).mul hf),marginal,lintegral_withDensity_eq_lintegral_mul₀' (diag_ae t) hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [radial] with r hr
  rw [Pi.mul_apply,Pi.mul_apply,←mul_assoc,diagonal_density t hr]

theorem marginal_mass (t : ℝ) :
    marginal t univ = ∫⁻ r,diagonal t r ∂μ := by
  rw [marginal,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

instance marginal_finite (t : ℝ) : IsFiniteMeasure (marginal t) := by
  have hm (r) : ‖UV.OpticalPairVolume.greenRow r‖ ≤ 1 := by
    have hi : Integrable (fun s => ‖UV.OpticalPairVolume.greenRow r s‖^2) μ :=
      (Lp.memLp _).integrable_norm_pow (by norm_num)
    have h : ‖UV.OpticalPairVolume.greenRow r‖^2 ≤ 1 := by
      rw [UV.ContinueCollarHSIdentity.radial_l2_norm_sq_integral]
      refine (integral_mono_ae hi (integrable_const (1:ℝ)) ?_).trans_eq (by simp [radialMeasure])
      filter_upwards [UV.OpticalPairVolume.green_row_coe r] with s hs
      rw [hs]
      exact pow_le_one₀ (norm_nonneg _) (UV.OpticalPairVolume.green_row_bound _ _)
    nlinarith
  refine ⟨?_⟩
  rw [marginal_mass]
  let A := UV.OpticalPairVolume.heatSlope (t/2)
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (‖A‖^2)) ?_).trans_lt (by simp)
  intro r
  rw [diagonal_coe]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hm r))) 2)

end UV.AxialBridge
