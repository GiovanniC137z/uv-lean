import UV.PairDiracDifferentiate
import UV.PairDiracKinetic

/-! The integrated unmarked section recovers Φ of the physical
square. Evaluate on the fixed eigenbasis of the background rather
than choosing a new basis for every duration. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B) {L a : ℝ} (d : ℕ) (V : ι → Mat J)

omit [Fintype J] [DecidableEq J] in
theorem real_matrix (r : ℝ) (A : Mat J) : (r:ℂ) • A=r • A := by
  ext i j
  simp [Complex.real_smul]

theorem scaled_diagonal (r : ℝ) :
    r • B=diagMap h (fun i => (r:ℂ)*h.eigenvalues i) := by
  rw [←real_matrix,←diag_smul,←diag_matrix h]

theorem scaled_heat (V : ι → Mat J) (r : ℝ) :
    coefficient .closed (r • B) V ∅ =
      diagMap h (fun i => (Real.exp (-((r*h.eigenvalues i)^2)):ℂ)) := by
  rw [heat_zero (hermitian_scale h r)]
  have he : -((r • B)*(r • B))=(rotation h).val*
      diagonal (fun i => -(((r*h.eigenvalues i:ℝ):ℂ)^2))*((rotation h)⁻¹).val := by
    rw [scaled_diagonal h r,diag_mul]
    simp only [Complex.ofReal_mul,sq,diagMap,←Matrix.diagonal_neg,mul_neg,neg_mul]
  rw [he,NormedSpace.exp_units_conj,Matrix.exp_diagonal,diagMap]
  congr 3
  funext i
  simp only [Pi.coe_exp,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.exp_eq_exp_ℂ]

theorem at_duration (L a : ℝ) {t : ℝ} (ht : 0<t) :
    evolved d V ∅ L (2*a) (a • B) t =
      diagMap h (fun i => ((1/2*proper d L (physicalSquare a (h.eigenvalues i)) t:ℝ):ℂ)) := by
  rw [evolved,smul_smul,scaled_heat h,diag_smul]
  congr 1
  funext i
  rw [←Complex.ofReal_mul]
  congr 1
  rw [massWeight,mul_assoc,←Real.exp_add,proper]
  have e : -(2*a)^2*t+ -((Real.sqrt t*a*h.eigenvalues i)^2)=
      -physicalSquare a (h.eigenvalues i)*t := by
    rw [physicalSquare,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ht.le]
    ring
  rw [e]
  ring

theorem heat_integral (hL : 0<L) (ha : 0<a) :
    (∫ t,evolved d V ∅ L (2*a) (a • B) t ∂dt)=
      diagMap h (fun i => ↑(Phi d L (physicalSquare a (h.eigenvalues i)))) := by
  let f := fun i t => ((1/2*proper d L (physicalSquare a (h.eigenvalues i)) t:ℝ):ℂ)
  have hi (i) : Integrable (f i) dt :=
    ((proper_int d hL (positive_mass ha _)).const_mul (1/2:ℝ)).ofReal
  have eq (i) : (∫ t,f i t ∂dt)=↑(Phi d L (physicalSquare a (h.eigenvalues i))) := by
    unfold f
    rw [integral_complex_ofReal,integral_const_mul,proper_eq d hL (positive_mass ha _)]
  apply Eq.trans (b:=∫ t,diagMap h (fun i => f i t) ∂dt)
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => at_duration h d V L a ht))
  simp_rw [finite_spectrum h]
  rw [integral_finset_sum _ (fun i _ => (hi i).smul_const (projection h i))]
  simp only [integral_smul_const,eq]

end UV.PairPlane.Diagonal
