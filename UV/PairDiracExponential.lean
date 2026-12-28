import UV.PairDiracDiagonalize
import UV.PairDiracAllOrders

/-! The resulting differentiated closed operator at every base
point is the heat of the full square. The second-order contact is
already present in this square. No vertex is assigned separately. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

theorem heat_zero {B : Mat J} (h : IsHermitian B) (V : ι → Mat J) :
    coefficient .closed B V ∅=NormedSpace.exp ℂ (-(B*B)) := by
  have he : -(B*B)=(rotation h).val*
      diagonal (fun i => -((h.eigenvalues i:ℂ)^2))*((rotation h)⁻¹).val := by
    have hg : B*B=diagMap h (fun i => (h.eigenvalues i:ℂ)^2) := by
      simpa only [←sq,←diag_matrix] using
        diag_mul h (fun i => (h.eigenvalues i:ℂ)) (fun i => (h.eigenvalues i:ℂ))
    rw [hg,diagMap,←Matrix.diagonal_neg,mul_neg,neg_mul]
  rw [free_operator h,he,NormedSpace.exp_units_conj,Matrix.exp_diagonal,diagMap]
  congr 3
  funext i
  simp only [Pi.coe_exp,value,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.exp_eq_exp_ℂ]

theorem contact_square (D U V : Mat J) :
    HasDerivAt (fun t : ℝ =>
      deriv (fun r : ℝ => (D+t • U+r • V)*(D+t • U+r • V)) 0)
      (U*V+V*U) 0 := by
  have hh (A B : Mat J) : HasDerivAt (fun s : ℝ => A+s • B) B 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A
  have hk (t : ℝ) : deriv (fun r : ℝ => (D+t • U+r • V)*(D+t • U+r • V)) 0 =
      V*(D+t • U)+(D+t • U)*V := by
    simpa using ((hh (D+t • U) V).fun_mul (hh (D+t • U) V)).deriv
  simp_rw [hk]
  rw [add_comm (U*V)]
  exact ((hh D U).const_mul V).fun_add ((hh D U).mul_const V)

end UV.PairPlane.Diagonal
