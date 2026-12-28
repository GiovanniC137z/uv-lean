import UV.OpticalEndpointInfiniteHigh
import UV.OpticalEndpointInfiniteSoft
import UV.MovingIntervalFourier

/-! The alternative minimum-length bound of the displayed high-momentum comparison. Each transverse end contributes half the surviving exponential. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

def lowerLength (p : M.Path) (d : ℝ) :=
  0<d ∧ (∀ t∈Icc (0:ℝ) M.T,d≤M.aperture p t) ∧ ∃ t∈Icc (0:ℝ) M.T,d=M.aperture p t

theorem depth_minimum (p : M.Path) : ∃ d,M.lowerLength p d := by
  have b : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
  obtain ⟨u,h,m⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr M.ht.le) b.continuousOn
  exact ⟨M.aperture p u,M.width_pos (p.property u h),fun t ht=>m ht,u,h,rfl⟩

theorem half_tail {x y : ℝ} (b : y≤x) :
    x*exp (-x)≤2*exp (-(y/2)) := by
  have e : x≤2*exp (x/2) := by linarith [add_one_le_exp (x/2)]
  refine (mul_le_mul_of_nonneg_right e (exp_nonneg _)).trans ?_
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

def weightedEnd (r k : ℝ) := M.pulse r*exp (-(M.width r*k))

theorem end_comparison {r k d : ℝ} (h : r∈Ioc (0:ℝ) 1) (hk : 0<k) (b : d≤M.width r) :
    M.weightedEnd r k≤2/(M.a*k)*exp (-(d*k/2)) := by
  have e:=M.ha
  have f:=half_tail (mul_le_mul_of_nonneg_right b hk.le)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos e hk)).mpr
  rw [weightedEnd]
  refine le_trans ?_ f
  rw [show M.pulse r*exp (-(M.width r*k))*(M.a*k)=M.a*M.pulse r*k*exp (-(M.width r*k)) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (M.comparison h).1 hk.le)
    (exp_nonneg _)

end Model

end UV.OpticalMoment
