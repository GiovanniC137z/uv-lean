import UV.OpticalEndpointProduct

/-! A constant change of the off-diagonal phase conjugates the flow. This reconciles the signs of the Fock and inverse conventions and also treats arbitrary angular origins. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Flow

def turnPhase (z : ℂ) : Pair →L[ℝ] Pair :=
  (z • (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem turn_phase (z : ℂ) (q : Pair) : turnPhase z q = (z*q.1,q.2) := rfl

theorem turn_drive (z : ℂ) (h : ‖z‖=1) (m : ℝ) (w : ℂ) (q : Pair) :
    turnPhase z (drive m w q) = drive m (z*w) (turnPhase z q) := by
  have e : z * conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h];norm_num
  change (z*(-(m:ℂ)*q.1+w*q.2),conj w*q.1+(m:ℂ)*q.2)=
    (-(m:ℂ)*(z*q.1)+z*w*q.2,conj (z*w)*(z*q.1)+(m:ℂ)*q.2)
  rw [map_mul]
  apply Prod.ext
  · dsimp;ring
  · dsimp
    rw [show conj z*conj w*(z*q.1)=z*conj z*(conj w*q.1) by ring,e,one_mul]

variable {V : ℝ→ℂ}
theorem turn_iter (z : ℂ) (h : ‖z‖=1) (m : ℝ) (v : Continuous V) (n : ℕ) (t : ℝ) :
    turnPhase z (iter m V n t)=iter m (fun s=>z*V s) n t := by
  induction n generalizing t with
  | zero => simp [iter,turn_phase]
  | succ n ih =>
    rw [iter,iter,←(turnPhase z).intervalIntegral_comp_comm
      ((driven m v (iter_ct m V v n)).intervalIntegrable 0 t)]
    simp_rw [turn_drive z h,ih]

theorem rotate_diagonal (z : ℂ) (h : ‖z‖=1) (m : ℝ) (v : Continuous V) (t : ℝ) :
    diagonal m (fun s=>z*V s) t=diagonal m V t := by
  have a := (series_sum m v t).mapL (turnPhase z)
  simp_rw [turn_iter z h m v] at a
  have e := congrArg Prod.snd (a.unique (series_sum m (continuous_const.mul v) t))
  change y m V t=y m (fun s=>z*V s) t at e
  rw [diagonal,diagonal,e]
end Flow

namespace Model
variable {cal : Bool} (M : Model cal)
theorem rotate (N : ℕ) (p : M.Path) {φ : ℝ→ℂ} (c : Continuous φ)
    (z : ℂ) (h : ‖z‖=1) :
    M.determinant N p (fun s=>z*φ s)=M.determinant N p φ := by
  have k : M.factor p (fun s=>z*φ s)=M.factor p φ := by
    funext i
    have e : M.field p (fun s=>z*φ s) i=fun s=>z*M.field p φ i s := by
      funext s
      rw [field,drive,field,drive]
      ring
    rw [factor,factor,e]
    exact Flow.rotate_diagonal z h M.m (M.drive_c p (M.charged i) c) M.T
  rw [determinant,determinant,k]

end Model

end UV.OpticalMoment
