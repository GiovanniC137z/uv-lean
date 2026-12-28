import UV.OpticalEndpointCircleDagger
import UV.OpticalEndpointCircleReflection

/-! One occupied vacuum factor is the sum of the two reflected half amplitudes, including the state with the opposite occupation at the cut. -/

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
variable (l : ℤ) (k : Site)
def driveAt (q : M.History) := M.field q.1 (M.shift l q) k
theorem driveAt_c (q : M.History) : Continuous (M.driveAt l k q) :=
  M.drive_c q.1 (M.charged k) (M.shift_c l q)
theorem driveAt_m : Measurable (Function.uncurry (M.driveAt l k)) :=
  M.field_m (p:=fun q : M.History=>q.1) (φ:=M.shift l) (k:=fun _=>k) measurable_fst
    measurable_const (M.shift_m l)

theorem cut_drive (r : Bool) (q : M.History) {t : ℝ} (ht : t∈Icc (0:ℝ) M.half.T) :
    M.half.driveAt l k (M.segment r q) t=M.driveAt l k q (if r then M.T-t else t) := by
  simp only [driveAt,field,drive,shift,M.segment_angle r q ht,M.segment_r r q ht]
  rfl

def kept (q : M.History) := Flow.diagonal M.m (M.driveAt l k q) M.T
def changed (q : M.History) := Flow.offSlot M.m (M.driveAt l k q) M.T

theorem kept_m : Measurable (M.kept l k) :=
  measurable_const.mul (Flow.y_m M.m (s:=fun _=>M.T)
    (M.driveAt_m l k) (M.driveAt_c l k) measurable_const)
theorem changed_m : Measurable (M.changed l k) :=
  measurable_const.mul (Flow.x_m M.m (s:=fun _=>M.T)
    (M.driveAt_m l k) (M.driveAt_c l k) measurable_const)
theorem changed_le (q : M.History) : ‖M.changed l k q‖≤‖M.kept l k q‖ := by
  rw [changed,Flow.offSlot,kept,Flow.diagonal,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (Flow.separation M.hm (M.driveAt_c _ _ q) M.ht.le).le (norm_nonneg _)

theorem occupied (q : M.History) :
    M.kept l k q=M.reflected (M.half.changed l k) q+M.reflected (M.half.kept l k) q :=
  Flow.reflect_entry M.m M.ht (M.driveAt_c l k q) (M.half.driveAt_c l k (M.segment true q))
    (L:=M.half.driveAt l k (M.segment false q)) (fun _ h=>(M.cut_drive l k false q h).symm)
    (fun _ h=>(M.cut_drive l k true q h).symm)

end Model

end UV.OpticalMoment
