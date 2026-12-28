import UV.OpticalEndpointModel
import UV.OpticalBulkSine

/-! A smooth real half-line packet is supplied only in position space. Its measured sine profile uses the isometric dilation and no endpoint cutoff. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.OpticalBulk

structure NormalPacket where
  h : ℝ→ℝ
  smooth : ContDiff ℝ ∞ h
  compact : HasCompactSupport h
  left : ∀ y≤0,h y=0
  unit : (∫ y,h y^2)=1

namespace NormalPacket
variable (H : NormalPacket)

def read (a η : ℝ) := sqrt (2/π)*sqrt a*sineIntegral H.h (a*η)

theorem read_exact {a : ℝ} (ha : 0<a) (η : ℝ) : H.read a η=sineReadout H.h a η :=
  (sineReadout_scaling H.left ha η).symm

theorem read_zero (a : ℝ) : H.read a 0=0 := by simp [read,sineIntegral]

theorem read_neg (a η : ℝ) : H.read a (-η) = -H.read a η := by
  simp only [read,sineIntegral,mul_neg,neg_mul,sin_neg,integral_neg]

theorem sine_c : Continuous (sineIntegral H.h) := by
  refine continuous_of_dominated (F:=fun u y : ℝ=>H.h y*sin (u*y))
    (bound:=fun y=>‖H.h y‖) ?_ ?_
    (H.smooth.continuous.integrable_of_hasCompactSupport H.compact).norm ?_
  · intro u
    exact (H.smooth.continuous.mul
      (continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · intro u
    filter_upwards with y
    rw [norm_mul,Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  · filter_upwards with y
    exact continuous_const.mul (continuous_sin.comp (continuous_id.mul continuous_const))

theorem read_c : Continuous (Function.uncurry H.read) :=
  (continuous_const.mul (continuous_sqrt.comp continuous_fst)).mul
    (H.sine_c.comp (continuous_fst.mul continuous_snd))

theorem dilated_unit {a : ℝ} (ha : 0<a) :
    (∫ y : ℝ,((sqrt a)⁻¹*H.h (y/a))^2)=1 := by
  have d:=(Measure.integral_comp_mul_left (fun y=>H.h y^2) a⁻¹)
  rw [H.unit,inv_inv,abs_of_pos ha,smul_eq_mul,mul_one] at d
  simp only [mul_pow,inv_pow,sq_sqrt ha.le,div_eq_inv_mul]
  rw [integral_const_mul,d,inv_mul_cancel₀ ha.ne']

end NormalPacket

end UV.OpticalMoment
