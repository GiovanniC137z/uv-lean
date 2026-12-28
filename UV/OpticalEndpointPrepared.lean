import UV.OpticalEndpointPayment
import UV.NeutralTipContinuousPath

/-! Ground conjugation of arbitrary bounded nonnegative endpoint observables. The wave lives in dr and its squared norm is the prepared L² cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

abbrev law := quarticRadiusLaw neutralChargeDensity
local instance lawProb : IsProbabilityMeasure law := neutral_density_data.1
def baseScale := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
abbrev mode := neutralEigenfunction neutralFrequency
abbrev energy := neutralFrequency^2
def unitWave (r : ℝ) := r^2*neutralProfile r

theorem wave_read {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r=mode r/baseScale := by
  unfold unitWave neutralProfile baseScale regularProfile mode
  rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.1.ne')]

theorem wave_m : Measurable unitWave :=
  (measurable_id.pow_const _).mul neutral_profile_normalized.1

theorem wave_integral (f : ℝ→ℝ) :
    (∫ r,f r ∂law)=∫ r,unitWave r^2*f r ∂radialMeasure := by
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change (ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*f r=(r^2*neutralProfile r)^2*f r
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring

structure Test where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  bound : ∃ C : ℝ,∀ r,f r≤C

def wave (F : Test) (r : ℝ) : ℂ := ((unitWave r*F.f r:ℝ):ℂ)

theorem wave_mem (F : Test) : MemLp (wave F) 2 radialMeasure := by
  obtain ⟨C,h⟩ := F.bound
  apply ((Lp.memLp neutralPreparedMode).norm.const_mul C).mono'
    (Complex.measurable_ofReal.comp (wave_m.mul F.m)).aestronglyMeasurable
  filter_upwards [neutral_prepared_mode_coe] with r hr
  change ‖wave F r‖ ≤ C*‖neutralPreparedMode r‖
  rw [wave,Complex.norm_real,norm_mul,Real.norm_of_nonneg (F.nn r),hr,
    Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right (h r) (norm_nonneg (unitWave r))

def vec (F : Test) := (wave_mem F).toLp (wave F)
theorem vec_coe (F : Test) : (vec F:ℝ→ℂ) =ᵐ[radialMeasure] wave F :=
  (wave_mem F).coeFn_toLp

theorem vec_sq (F : Test) : ‖vec F‖^2=∫ r,F.f r^2 ∂law := by
  rw [←half_norm,wave_integral]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with r h
  rw [h,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

end UV.OpticalMoment
