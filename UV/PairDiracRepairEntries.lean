import UV.PairDiracRepairGrading

/-! Coordinate estimates in the same spin representation. Projecting the Green kernel to entries introduces no dependence on a carrier or a photon momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Slot := Fin 4

def readSpin (i j : Slot) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Spin →ₗ[ℂ] ℂ)

theorem spin_read (i j : Slot) (A : Spin) : readSpin i j A = A i j := rfl

theorem spin_bound (i j : Slot) (A : Spin) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ Slot := EuclideanSpace.single j 1
  have h : ‖v‖=1 := by simp [v]
  have he := A.l2_opNorm_mulVec v
  rw [h,mul_one] at he
  refine le_trans ?_ he
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  change ‖A i j‖ ≤ ‖(A.mulVec v) i‖
  simp [v,Matrix.mulVec,dotProduct,EuclideanSpace.single_apply]

theorem alpha_cont : Continuous alpha := by
  suffices Isometry alpha from this.continuous
  refine Isometry.of_dist_eq fun x y => ?_
  have hd : slabVector (x-y) = slabVector x - slabVector y := by
    ext i
    cases i using Fin.cases <;> simp [slabVector]
  have ha : alpha x-alpha y = alpha (x-y) := by rw [alpha,alpha,alpha,hd,slash_sub]
  rw [dist_eq_norm_sub,dist_eq_norm_sub,ha,alpha_norm]

theorem phase_spin (x : K) : beta * alpha x * beta = -alpha x := by
  rw [eq_neg_of_add_eq_zero_left (flip x),neg_mul,mul_assoc,beta_sq,mul_one]

theorem off_trace (x : K) : Matrix.trace (alpha x) = 0 := slash_trace_zero _

theorem odd_zero {A : Spin} (h : beta*A*beta = -A) : A.trace = 0 := by
  have he := congrArg Matrix.trace h
  rw [Matrix.trace_neg,Matrix.trace_mul_comm,←mul_assoc,beta_sq,one_mul] at he
  linear_combination he / 2

theorem mixed_zero (p : Fibre) (T t s : ℝ) (x : K) :
    Matrix.trace (green (empty p) T t s * alpha x) = 0 := by
  have hz : (beta*alpha x).trace = 0 := by
    have he := congrArg Matrix.trace (flip x)
    rw [Matrix.trace_add,Matrix.trace_mul_comm (alpha x),Matrix.trace_zero] at he
    linear_combination he / 2
  rw [free_green]
  split_ifs
  · rw [smul_mul_assoc,particle_expr,smul_mul_assoc,add_mul,one_mul,
      Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,off_trace,hz]
    simp
  rw [neg_mul,smul_mul_assoc,hole_expr,smul_mul_assoc,sub_mul,one_mul,
    Matrix.trace_neg,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,off_trace,hz]
  simp

end UV.FixedShell
