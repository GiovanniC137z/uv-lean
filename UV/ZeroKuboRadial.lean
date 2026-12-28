import UV.ZeroKuboAccretive
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual determinant derivative along the radial coupling. Factoring at the current matrix avoids choosing a complex logarithm across a cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

open Polynomial
open scoped Polynomial Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
def radial (A : Mat I) (t : ℝ) := Real.log ‖(compressedPencil A t).det‖

def inverseAt (A : Mat I) (t : ℝ) := Ring.inverse (compressedPencil A t)

theorem origin (A : Mat I) : HasDerivAt (radial A) (A.trace.re) 0 := by
  let P := (1+(X : ℂ[X]) • A.map C).det
  have hp : ∀ z, P.eval z = (1+z • A).det := by
    intro z
    simp [P,eval_det,←smul_eq_mul_diagonal]
  have hd := P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0 = _ from Matrix.derivative_det_one_add_X_smul A] at hd
  have hf : HasDerivAt (fun z : ℂ => (1+z • A).det) A.trace 0 := by
    simpa only [←hp] using hd
  have hz := hf.clog (by simp)
  simpa [Complex.log_re,radial,compressedPencil] using hz.real_of_complex

theorem radial_deriv {A : Mat I} (h : Skew A) (t : ℝ) :
    HasDerivAt (radial A) (inverseAt A t*A).trace.re t := by
  let U := compressedPencil A t
  let B := inverseAt A t*A
  have hu : IsUnit U := firm_unit (pencil_firm h t)
  have hmul : U*B=A := by
    change U*(Ring.inverse U*A) = _
    rw [←mul_assoc,Ring.mul_inverse_cancel U hu,one_mul]
  have he (s : ℝ) : compressedPencil A s=U*compressedPencil B (s-t) := by
    change _ = U*(1+((s-t:ℝ):ℂ) • B)
    rw [mul_add,mul_one,Matrix.mul_smul,hmul,Complex.ofReal_sub,sub_smul]
    unfold U compressedPencil
    abel
  have hx : U.det≠0 := isUnit_iff_ne_zero.mp (isUnit_iff_isUnit_det U |>.mp hu)
  have hn (s : ℝ) : (compressedPencil B (s-t)).det ≠ 0 := by
    have hi := firm_unit (pencil_firm h s)
    rw [he,isUnit_iff_isUnit_det,det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff] at hi
    exact hi.2
  have heq : radial A = fun s => Real.log ‖U.det‖ + radial B (s-t) := by
    funext s
    rw [radial,he,det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr (hn _))]
    rfl
  rw [heq]
  have hd : HasDerivAt (radial B) B.trace.re (t-t) := by simpa using origin B
  exact (hd.comp_sub_const _ _).const_add _

end UV.SlabPhoton.FiniteHop
