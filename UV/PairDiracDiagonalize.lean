import UV.PairDiracScalar
import UV.PairDiracDominator
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The unmarked operator is precisely the functional calculus of
the source, before any variations. Evaluation commutes with the
finite spectral resolution even at coincident eigenvalues. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B)

def projection (i : J) : Mat J :=
  (rotation h).val*Matrix.single i i 1*((rotation h)⁻¹).val

theorem finite_spectrum (f : J → ℂ) :
    diagMap h f=∑ i,f i • projection h i := by
  have he : diagonal f=∑ i,f i • (Matrix.single i i 1 : Mat J) := by
    ext a b
    by_cases h' : a=b
    · subst b
      simp [Matrix.sum_apply,Matrix.single_apply]
    · rw [Matrix.diagonal_apply_ne _ h',Matrix.sum_apply]
      symm
      exact Finset.sum_eq_zero fun i _ => by
        by_cases hi : a=i
        · subst i; simp [Matrix.single_apply,h',h'.symm]
        · simp [Matrix.single_apply,hi,hi.symm]
  rw [diagMap,he]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,projection]

theorem integrate_spectrum {f : J → ℝ → ℂ} (hi : ∀ i,Integrable (f i)) :
    (∫ w,diagMap h (fun i => f i w)) = diagMap h (fun i => ∫ w,f i w) := by
  simp_rw [finite_spectrum h]
  rw [integral_finset_sum _ (fun i _ => (hi i).smul_const (projection h i))]
  simp only [integral_smul_const]

theorem free_response (z : Line) (V : ι → Mat J) (cs : List Bool) :
    response z B V cs ∅ =
      diagMap h (fun i => scalarR z (h.eigenvalues i) cs) := by
  induction cs with
  | nil => simp [response,scalarR,diag_one]
  | cons c cs ih =>
    rw [response_cons,Finset.sum_empty,add_zero,ih,block_diag h,diag_mul]
    rfl

theorem free_part (D : Rule) (s : Bool) (V : ι → Mat J) (w : ℝ) :
    part D s B V ∅ w = diagMap h (fun i => scalarPart D (h.eigenvalues i) s w) := by
  rw [part,if_pos rfl,free_response h,←diag_one h,diag_smul,diag_sub,diag_smul]
  simp only [mul_one,scalarPart]

theorem free_operator (D : Rule) (V : ι → Mat J) :
    coefficient D B V ∅=diagMap h (fun i => value D (h.eigenvalues i)) := by
  simp only [coefficient,if_true,free_part h D]
  have he (s : Bool) := integrate_spectrum h
    (f:=fun i => scalarPart D (h.eigenvalues i) s) (fun i => scalar_int _ _ _)
  rw [he,he,diag_sub,diag_smul,←diag_one h,diag_smul]
  have ha (f g : J → ℂ) : diagMap h f+diagMap h g=diagMap h (fun i => f i+g i) := by
    rw [diagMap,diagMap,diagMap,←diagonal_add,mul_add,add_mul]
  rw [ha]
  simp only [mul_one,scalar_value]

end UV.PairPlane.Diagonal
