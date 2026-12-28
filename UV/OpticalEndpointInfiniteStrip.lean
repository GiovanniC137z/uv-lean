import UV.OpticalEndpointInfinitePaid

/-! Undo the line normalization. The harmonic is suppressed before division. Only a transverse incidence supplies a power of the optical heat length. -/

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

def markedRead (s a : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) : ℂ :=
  if k=0 then 0 else if a then
    ((exp (-(M.width (p.val t)*‖k‖)) * (gain s ‖k‖ ν*twoBandFrequencyBound ‖k‖ ν):ℝ):ℂ)*
      UV.openingFourierWave ν t
  else ((scalarGain s ‖k‖/‖k‖:ℝ):ℂ)*scalarEnd (M.aperture p) 0 t ν k

def signedRead (s a e : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :=
  if e then conj (M.markedRead s a p t k ν) else M.markedRead s a p t k ν

def share (h r : ℝ) := r^h*M.pulse r
def orders (a : Bool) : ℕ := if a then 1 else 0

theorem share_pos {r : ℝ} (hr : 0<r) (h : ℝ) : 0<M.share h r :=
  mul_pos (rpow_pos_of_pos hr _) (M.pulse_pos hr)

theorem branch_strip (h : ℝ) (s a : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :
    (unitEnd h s ‖k‖:ℂ)*M.branchEnd h s a p t k ν=
      (M.share h (p.val t):ℂ)^orders a*M.markedRead s a p t k ν := by
  by_cases b : k=0
  · simp [b,unitEnd,markedRead]
  have u : (unitEnd h s ‖k‖:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (unit_end_pos _ _ (norm_pos_iff.mpr b)).ne'
  cases a <;> simp only [orders,Bool.false_eq_true,if_false,if_true,pow_one,pow_zero,one_mul,
    branchEnd,cutScalar,instantaneous,cutTrans,atScale,markedRead,if_neg b,share,
    Complex.ofReal_div,Complex.ofReal_mul] <;> field_simp

theorem signed_strip (h : ℝ) (s a e : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :
    (unitEnd h s ‖k‖:ℂ)*M.viewEnd h s a e p t k ν=
      (M.share h (p.val t):ℂ)^orders a*M.signedRead s a e p t k ν := by
  cases e
  · exact M.branch_strip h s a p t k ν
  · simpa only [map_mul,map_pow,Complex.conj_ofReal] using
      congrArg (conj : ℂ→ℂ) (M.branch_strip h s a p t k ν)

end Model

end UV.OpticalMoment
