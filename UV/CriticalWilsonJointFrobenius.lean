import UV.ZeroSkewSections
import UV.WilsonChargeDetLower

/-! Matrix estimates independent of the section size. Use the operator norm only for the inverse of the skew shift. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.WilsonCharge UV.CellSpectrum Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

open scoped Matrix.Norms.L2Operator in
theorem shifted_squares (A B : Mat) (h : Aᴴ = -A) :
    squareSum ((1+A)⁻¹ * B) ≤ squareSum B := by
  refine (square_product_le _ _).trans ?_
  have hv : 0 ≤ squareSum B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa using (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (shifted_matrix A h).2 2) hv)

open scoped Matrix.Norms.Frobenius

theorem pair_price (A B : Mat) : ‖(A*B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have ht : (A*B).trace = ∑ p : I × I, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [ht]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  refine (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow,frobenius_square,frobenius_square,squareSum,squareSum]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  rw [Fintype.sum_prod_type (f:=fun p : I × I => ‖A p.1 p.2‖^2),
    Fintype.sum_prod_type (f:=fun p : I × I => ‖B p.2 p.1‖^2),
    Finset.sum_comm (f:=fun i j => ‖B j i‖^2)] at h
  exact h

theorem shifted_contract (A B : Mat) (h : Aᴴ = -A) :
    ‖(1+A)⁻¹ * B‖ ≤ ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),frobenius_square,frobenius_square]
  exact shifted_squares _ _ h

theorem mixed_trace (A C : Mat) (h : Aᴴ = -A) (hz : (A*C).trace = 0)
    (hc : A*C*A = 0) : (A * ((1+A)⁻¹ * C)).trace = 0 := by
  let R := (1+A)⁻¹
  have he : R*(1+A) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (shifted_matrix A h).1)
  have hr : R = 1-R*A := by rw [mul_add,mul_one] at he; exact eq_sub_of_add_eq he
  have tr : (A*(R*A*C)).trace = 0 := by
    rw [trace_mul_comm,Matrix.mul_assoc R A C,Matrix.mul_assoc R (A*C) A,hc,mul_zero,trace_zero]
  change (A*(R*C)).trace = 0
  rw [hr,sub_mul,one_mul,mul_sub,trace_sub,hz,tr,sub_zero]

end UV.CriticalWilson.Simultaneous
