import UV.WilsonChargeOperatorBound

/-! A cutoff-independent lower bound for the modulus of a regularized
determinant from a Hilbert–Schmidt size bound and a bounded inverse. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem square_product_le (A B : Mat I) :
    squareSum (A*B) ≤ ‖A‖^2*squareSum B := by
  have col (j : I) : (∑ i, ‖(A*B) i j‖^2) ≤ ‖A‖^2*∑ i, ‖B i j‖^2 := by
    let x : EuclideanSpace ℂ I := WithLp.toLp 2 (B.col j)
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
    exact h
  unfold squareSum
  rw [sum_comm,Finset.mul_sum,show (∑ i, ‖A‖ ^ 2 * ∑ j, ‖B i j‖ ^ 2) =
      ∑ j, ‖A‖^2 * ∑ i, ‖B i j‖^2 by simp_rw [Finset.mul_sum]; rw [sum_comm]]
  exact sum_le_sum fun j _ => col j

omit [DecidableEq I] in
private theorem product_trace_lower (A B : Mat I) :
    -(squareSum A+squareSum B)/2 ≤ (A*B).trace.re := by
  have q (a b : ℂ) : -(‖a‖^2+‖b‖^2)/2 ≤ (a*b).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (a*b))).1
    rw [norm_mul] at h
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have each := sum_le_sum (s:=univ) fun i (_ : i∈univ) =>
    sum_le_sum (s:=univ) fun j (_ : j∈univ) => q (A i j) (B j i)
  simp only [←sum_div,Finset.sum_neg_distrib,Finset.sum_add_distrib] at each
  unfold squareSum
  rw [sum_comm (f:=fun i j => ‖B i j‖^2)]
  simpa only [trace,Matrix.diag,mul_apply,Complex.re_sum] using each

/-- Multiplication of two finite trace-subtracted determinants restores
the crossed quadratic trace. -/
theorem regularized_det_product (A B : Mat I) :
    regularizedDet A*regularizedDet B =
      regularizedDet (A+B+A*B)*Complex.exp (A*B).trace := by
  have mat : 1+(A+B+A*B) = (1+A)*(1+B) := by noncomm_ring
  simp only [regularizedDet,mat,det_mul,trace_add]
  calc
    _ = ((1+A).det*(1+B).det)*Complex.exp (-A.trace-B.trace) := by rw [sub_eq_add_neg,Complex.exp_add]; ring
    _ = _ := by
      rw [mul_assoc ((1+A).det*(1+B).det),←Complex.exp_add]
      congr 2
      ring

set_option maxHeartbeats 800000 in
theorem regularized_det_lower {M R : ℝ} (A : Mat I) (un : IsUnit (1+A))
    (hs : squareSum A≤M) (hInv : ‖(1+A)⁻¹‖≤R) :
    Real.exp (-(1/2+R^2)*M) ≤ ‖regularizedDet A‖ := by
  let B := (1+A)⁻¹-1
  have unit := (isUnit_iff_isUnit_det _).mp un
  have bEq : B = -((1+A)⁻¹*A) := by
    have h := nonsing_inv_mul (1+A) unit
    rw [mul_add,mul_one] at h
    dsimp only [B]
    calc
      (1+A)⁻¹-1 = (1+A)⁻¹-((1+A)⁻¹+(1+A)⁻¹*A) := congrArg ((1+A)⁻¹ - ·) h.symm
      _ = _ := by abel
  have hB : squareSum B≤R^2*M := by
    have nn : 0≤squareSum A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    calc squareSum B = squareSum ((1+A)⁻¹*A) := by rw [bEq]; simp [squareSum]
         _ ≤ ‖(1+A)⁻¹‖^2*squareSum A := square_product_le ..
         _ ≤ R^2*M := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hInv 2) hs nn (sq_nonneg _)
  have invEq : A+B+A*B=0 := by
    have h := mul_nonsing_inv (1+A) unit
    dsimp [B]; rw [mul_sub,mul_one]; rw [add_mul,one_mul] at h
    rw [show A + ((1+A)⁻¹-1) + (A*(1+A)⁻¹-A) = ((1+A)⁻¹+A*(1+A)⁻¹)-1 by abel,h,sub_self]
  have prod := congrArg norm (regularized_det_product A B)
  rw [invEq,show regularizedDet (0:Mat I)=1 by simp [regularizedDet],one_mul,norm_mul,Complex.norm_exp] at prod
  have lower : -(M+R^2*M)/2 ≤ (A*B).trace.re := le_trans (by linarith only [hs,hB]) (product_trace_lower A B)
  have upper := (regularized_det_bound B).trans (Real.exp_le_exp.mpr (by linarith only [hB] : squareSum B/2 ≤ R^2*M/2))
  have lowerProd := (Real.exp_le_exp.mpr lower).trans (prod.ge.trans (mul_le_mul_of_nonneg_left upper (norm_nonneg _)))
  apply le_of_mul_le_mul_right (a:=Real.exp (R^2*M/2)) _ (Real.exp_pos _)
  rw [←Real.exp_add]
  convert lowerProd using 2; ring

end UV.WilsonCharge
