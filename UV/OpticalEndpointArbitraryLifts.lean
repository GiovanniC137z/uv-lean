import UV.OpticalEndpointArbitraryWeight
import UV.OpticalEndpointArbitraryDeterminant

/-! Sum all lifted spatial winds after Wilson transport. Each reversed wind is the complex conjugate of the transposed spin entry. -/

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


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator


abbrev Mesh:=Spatial × Slot
abbrev meshLaw:=M.cellLaw.prod (Measure.count (α:=Slot))
open scoped Classical
variable (p:M.Path) (A:Flux) (e:ℝ)

def matrixLift (t:ℝ) (x y:Mesh) (k:LiftIndex) :=
  M.matrixWeight (M.lapseAt p t) (M.cord x.1 y.1 k) x.2 y.2*M.oneImage p A e (t,x.1,y.1) k

def spatialStep (t:ℝ) (x y:Mesh) :=
  if x.1∈M.cell ∧ y.1∈M.cell then ∑' k,M.matrixLift p A e t x y k else 0

theorem matrixLift_adj (t:ℝ) (x y:Mesh) (k:LiftIndex) :
    M.matrixLift p A e t y x (-k)=conj (M.matrixLift p A e t x y k) := by
  rw [matrixLift,matrixLift,cord_rev,weight_flip,oneImage_rev,map_mul]

theorem spatialStep_adj (t:ℝ) (x y:Mesh) :
    M.spatialStep p A e t y x=conj (M.spatialStep p A e t x y) := by
  unfold spatialStep
  by_cases h:x.1∈M.cell ∧ y.1∈M.cell
  · rw [if_pos h,if_pos h.symm,←(Equiv.neg LiftIndex).tsum_eq (M.matrixLift p A e t y x),Complex.conj_tsum]
    exact tsum_congr (fun _=>M.matrixLift_adj ..)
  · rw [if_neg h,if_neg (mt And.symm h),map_zero]

theorem matrixLift_le (t:ℝ) (x y:Mesh) (k:LiftIndex) :
    ‖M.matrixLift p A e t x y k‖≤M.spreadRate (p.val (M.clip t))*
      M.liftedDensity (2*M.lapseAt p t) x.1 y.1 k := by
  rw [matrixLift,norm_mul,oneImage_abs,factor_width]
  have h:=mul_le_mul_of_nonneg_left
    (M.entry_width (M.lapseAt_pos p t) (M.cord x.1 y.1 k) x.2 y.2) (abs_nonneg M.g)
  unfold liftedDensity cord at *
  unfold lapseAt at *
  dsimp only
  convert h using 1 <;> ring

theorem matrixLift_sum (t:ℝ) (x y:Mesh) :
    Summable (fun k=>‖M.matrixLift p A e t x y k‖) :=
  ((M.lifted_sum (mul_pos (by norm_num) (M.lapseAt_pos p t)) x.1 y.1).mul_left
    (M.spreadRate (p.val (M.clip t)))).of_nonneg_of_le (fun _=>norm_nonneg _)
      (M.matrixLift_le p A e t x y)

theorem spatialStep_le (t:ℝ) (x y:Mesh) :
    ‖M.spatialStep p A e t x y‖≤M.spreadRate (p.val (M.clip t))*M.images (2*M.lapseAt p t) x.1 y.1 := by
  unfold spatialStep
  split
  · change _≤_*(∑' k,M.liftedDensity _ x.1 y.1 k)
    rw [←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (M.matrixLift_sum p A e t x y)).trans
      ((M.matrixLift_sum p A e t x y).tsum_le_tsum (M.matrixLift_le p A e t x y)
        ((M.lifted_sum (mul_pos (by norm_num) (M.lapseAt_pos p t)) x.1 y.1).mul_left _))
  · rw [norm_zero]
    exact mul_nonneg (M.spreadRate_nn _) (twoBand_heat_envelope_nonneg ..)

end Model

end UV.OpticalMoment
