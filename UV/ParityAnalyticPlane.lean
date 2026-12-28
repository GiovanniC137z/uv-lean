import UV.ParityAnalyticClifford

/-! Finite sections of the minimally coupled Dirac square in
sector-plane Fourier coordinates. For direction +Q the matrix has
row k+Q and column k. The returning source has the opposite orientation. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane Classical

variable {K : Type} [Fintype K] [DecidableEq K]
  (p : K → ScalarMomentum) (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)

def slashGrid : Modes K := diagonal (fun i => diracSlash (p i))
def plane : Modes K := Matrix.of fun i j => if p i=p j+Q then diracSlash u.val else 0

theorem free_grid (t : ℝ) :
    (-t) • (slashGrid p*slashGrid p)=thermalDiag (fun i => -t*‖p i‖^2) := by
  rw [slashGrid,diagonal_mul_diagonal,←diagonal_smul,thermalDiag]
  congr 1
  funext i
  rw [Pi.smul_apply,diracSlash_sq,MulAction.mul_smul]
  have he : ((‖p i‖^2:ℝ):ℂ) • (1:DiracMatrix)=(‖p i‖^2:ℝ) • (1:DiracMatrix) := by
    ext j k
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  rw [he]

omit [DecidableEq K] [Fintype K] in
theorem plane_front (i j : K) : plane p Q u j i=
    if p j=p i+Q then diracSlash u.val else 0 := rfl

omit [DecidableEq K] [Fintype K] in
theorem plane_back (i j : K) : plane p (-Q) u i j=
    if p j=p i+Q then diracSlash u.val else 0 := by
  have he : p i=p j+ -Q ↔ p j=p i+Q := by
    rw [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  simp only [plane_front,he]

omit [DecidableEq K] [Fintype K] in
theorem contact_value (i j : K) :
    scalarTrace (plane p (-Q) u i j*plane p Q u j i)=if p j=p i+Q then 4 else 0 := by
  rw [plane_back,plane_front]
  split
  · rw [unit_square]
    change (Matrix.trace (1:DiracMatrix)).re=_
    simp
  simp

theorem mixed_entry (V : Modes K) (i j : K) :
    cross (slashGrid p) V i j=V i j*diracSlash (p j)+diracSlash (p i)*V i j := by
  rw [cross,Matrix.add_apply,slashGrid,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem spin_value (hQ : ⟪u.val,Q⟫=0) (i j : K) :
    scalarTrace (cross (slashGrid p) (plane p (-Q) u) i j*
      cross (slashGrid p) (plane p Q u) j i)=
      if p j=p i+Q then 4*((2*⟪u.val,p i⟫)^2+‖Q‖^2) else 0 := by
  rw [mixed_entry,mixed_entry,plane_back,plane_front]
  split
  next he =>
    rw [he,add_comm (diracSlash u.val * _),add_comm (diracSlash u.val * _)]
    exact spin_scalar Q (p i) u hQ
  simp

end UV.ParityFinish
