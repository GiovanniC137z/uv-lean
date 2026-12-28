import UV.OpticalEndpointOrderedBand

/-! The sign of a zero-charge hopping slot depends only on its orientation and the sign of the common scalar coupling. It does not depend on the photon-free mode, visit or radial depth. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


def orientationSign (i:Bool) : ℂ := (if i then -1 else 1)*(if M.g<0 then -1 else 1)
theorem orientationSign_unit (i:Bool) : ‖M.orientationSign i‖=1 := by
  unfold orientationSign
  split_ifs <;> norm_num

theorem slot_sign (i:Bool) (t s:ℝ) :
    M.directSlot i t s=(if i then -1 else 1)*(‖M.directSlot i t s‖:ℂ) := by
  rw [directSlot,bareSlot_explicit]
  cases i <;> simp only [if_true,Bool.false_eq_true,if_false] <;> split <;>
    simp only [norm_neg,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _),norm_zero,
      Complex.ofReal_zero,mul_zero,one_mul,neg_mul]

theorem coupling_sign (z:ℝ) (h:0≤z) :
    (M.g:ℂ)*(z:ℂ)=(if M.g<0 then -1 else 1)*(‖(M.g:ℂ)*(z:ℂ)‖:ℂ) := by
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg h,
    Real.norm_eq_abs,Complex.ofReal_mul]
  split
  · rename_i u
    rw [abs_of_neg u,Complex.ofReal_neg]
    ring
  · rename_i u
    rw [abs_of_nonneg (le_of_not_gt u),one_mul]

theorem band_sign (p:M.Path) (k:Site) (i:Bool) (t s:ℝ) :
    (M.band p k i).val t s=M.orientationSign i*(‖(M.band p k i).val t s‖:ℂ) := by
  change M.directSlot i t s*((M.g:ℂ)*↑(M.modeGauss (M.lapseAt p s) k))=
    M.orientationSign i*(‖M.directSlot i t s*((M.g:ℂ)*↑(M.modeGauss (M.lapseAt p s) k))‖:ℂ)
  rw [norm_mul,Complex.ofReal_mul,orientationSign,mul_mul_mul_comm (if i then (-1:ℂ) else 1)]
  exact congrArg₂ (·*·) (M.slot_sign i t s) (M.coupling_sign _ (exp_nonneg _))

end Model

end UV.OpticalMoment
