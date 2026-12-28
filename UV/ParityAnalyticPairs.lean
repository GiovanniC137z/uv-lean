import UV.ParityAnalyticFourSpin

/-! Contributions of each ordered momentum pair to the direct term
and the two separated marks in the differentiated Dirac heat trace. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator
variable {K : Type} [Fintype K] [DecidableEq K]

theorem traced_diag (U V : Modes K) (w : K → ℝ) :
    spinTrace (V*U*thermalDiag w)=∑ i,∑ j,w i*scalarTrace (V i j*U j i) := by
  change (∑ i,scalarTrace ((V*U*thermalDiag w) i i))=_
  simp only [diagonal_right,map_smul]
  simp only [Matrix.mul_apply,map_sum,smul_eq_mul,Finset.mul_sum]

theorem contact_pair (U V : Modes K) (w : K → ℝ) :
    spinTrace (cross U V*thermalDiag w)=
      ∑ i,∑ j,(w i+w j)*scalarTrace (V i j*U j i) := by
  rw [cross,add_mul,map_add,traced_diag,traced_diag,Finset.sum_comm (f:=fun i j =>
    w i*scalarTrace (U i j * V j i))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul]
  have he : scalarTrace (U j i*V i j)=scalarTrace (V i j*U j i) :=
    congrArg Complex.re (Matrix.trace_mul_comm _ _)
  rw [he]

theorem ordered_pair (U V : Modes K) (w : K → ℝ) (s : ℝ) :
    spinTrace (V*along (thermalDiag w) (thermalDiag w) U s)=
      ∑ i,∑ j,Real.exp ((1-s)*w i+s*w j)*scalarTrace (V i j*U j i) := by
  rw [along,diagonal_flow,diagonal_flow,←Matrix.mul_assoc,traced_diag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_left,mul_smul_comm,map_smul,smul_eq_mul,Real.exp_add,mul_assoc]

end UV.ParityFinish
