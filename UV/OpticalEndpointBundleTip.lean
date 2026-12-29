import UV.OpticalEndpointBundlePhoton
import UV.OpticalEndpointGapClock

/-! Geometry of the cell containing the minimum. A third-power time mesh gives a fourth inverse moment, with no centrifugal penalty. -/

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


open Gap UV.NeutralTipCharge UV.OpticalCurrentCone

theorem small_tip (p:M.Path) (hp:Gap.envelope p≠⊤) (b:least p≤1) :
    ∃ n k:ℕ,k<2^n ∧ shrink*(widthScale*(least p/(1+rough p)))≤shrink^n ∧
      ∀ s∈Icc (grid M.T n k) (grid M.T n (k+1)),p.val s≤2*least p := by
  obtain ⟨t,m,e,_⟩:=least_attained M.ht p
  have a:=least_pos M.ht p
  have d:=rough_nn p
  have v:0<least p/(1+rough p):=by positivity
  have w:least p/(1+rough p)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨n,l,u⟩:=choose_scale (Real.sqrt_pos.mpr v) (Real.sqrt_le_one.mpr w)
  rw [Real.sq_sqrt v.le] at l u
  obtain ⟨k,hk,htk⟩:=grid_cover m n
  refine ⟨n,k,hk,l,fun s hs=>?_⟩
  have f:=le_trans (le_abs_self _) (cell_modulus hp hk hs)
  have g:=(abs_le.mp (cell_modulus hp hk htk)).1
  have z:2*(Gap.chain p*shrink^n) ≤ least p := by
    have r:=shrink_pos
    have o:=sub_pos.mpr shrink_lt
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (div_le_div_of_nonneg_right (show rough p≤1+rough p by linarith) o.le) u (by positivity)
      (by positivity)) zero_le_two).trans_eq ?_
    unfold widthScale
    field_simp
  linarith

def fourthSpend (p:M.Path) := neutralRadialOccupation (fun r=>r⁻¹^4) p

theorem fourth_nn (p:M.Path) : 0≤M.fourthSpend p :=
  intervalIntegral.integral_nonneg M.ht.le fun _ _ => by positivity

theorem fourth_int (p:M.Path) {s t:ℝ} (hs:s∈Icc (0:ℝ) M.T) (ht:t∈Icc (0:ℝ) M.T) :
    IntervalIntegrable (fun y=>(p.val y)⁻¹^4) volume s t := by
  apply ContinuousOn.intervalIntegrable
  exact ((p.val.continuous.continuousOn.inv₀ (fun y hy=>
    (p.property y (uIcc_subset_Icc hs ht hy)).ne')).pow _)

end Model

end UV.OpticalMoment
