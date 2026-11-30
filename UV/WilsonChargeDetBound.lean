import UV.WilsonChargePlacements
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Complex.Liouville

/-! Dimension-independent estimates for the trace-subtracted Wilson
determinant on a Fourier section. The estimates allow arbitrary operator size. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset
open scoped ComplexConjugate ComplexOrder Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def squareSum (A : Mat ι) : ℝ := ∑ i, ∑ j, ‖A i j‖^2
def regularizedDet (A : Mat ι) := (1+A).det*Complex.exp (-A.trace)

omit [DecidableEq ι] in
private theorem gram_trace (A : Mat ι) : (Aᴴ*A).trace.re=squareSum A := by
  simp only [trace,Matrix.diag,mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.re_sum,squareSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_re]

private theorem gram_det_bound (B : Mat ι) :
    ‖B.det‖^2 ≤ Real.exp ((Bᴴ*B).trace.re-Fintype.card ι) := by
  let pos := posSemidef_conjTranspose_mul_self B
  let eig := pos.isHermitian.eigenvalues
  have eq : ‖B.det‖^2=∏ i,eig i := by
    have d := congrArg Complex.re pos.isHermitian.det_eq_prod_eigenvalues
    change (Bᴴ*B).det.re=(∏ i,(eig i:ℂ)).re at d
    rw [det_mul,det_conjTranspose,Complex.star_def,mul_comm,Complex.mul_conj,←Complex.sq_norm,
      ←Complex.ofReal_prod,Complex.ofReal_re,Complex.ofReal_re] at d
    exact d
  have tr : (Bᴴ*B).trace.re = ∑ i, eig i := by
    rw [pos.isHermitian.trace_eq_sum_eigenvalues]
    change (∑ i, (eig i:ℂ)).re = _
    rw [←Complex.ofReal_sum,Complex.ofReal_re]
  rw [eq,tr,show (∑ i,eig i)-(Fintype.card ι:ℝ) = ∑ i, (eig i-1) by simp [sum_sub_distrib],Real.exp_sum]
  apply prod_le_prod (fun _ _ => pos.eigenvalues_nonneg _)
  intro i _
  linarith only [Real.add_one_le_exp (eig i-1)]

/-- The Hilbert–Schmidt bound for the actual finite regularized determinant.
It uses no small-coupling or dimension-dependent constant. -/
theorem regularized_det_bound (A : Mat ι) :
    ‖regularizedDet A‖ ≤ Real.exp (squareSum A/2) := by
  have bound := gram_det_bound (1+A)
  have trace : ((1+A)ᴴ*(1+A)).trace.re = (Fintype.card ι : ℝ)+2*A.trace.re+squareSum A := by
    simp only [conjTranspose_add,conjTranspose_one,add_mul,mul_one,one_mul,mul_add,
      trace_add,trace_one,trace_conjTranspose,Complex.add_re,Complex.natCast_re,
      Complex.star_def,Complex.conj_re,gram_trace]
    ring
  rw [trace] at bound
  have h : ‖(1+A).det‖ ≤ Real.exp (A.trace.re+squareSum A/2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [sq (Real.exp _),←Real.exp_add]
    convert bound using 2; ring
  rw [regularizedDet,norm_mul,Complex.norm_exp,Complex.neg_re]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add]; congr 1; ring)

open scoped Matrix.Norms.Frobenius

theorem frobenius_square (A : Mat ι) : ‖A‖^2 = squareSum A := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity : 0≤∑ i, ∑ j, ‖A i j‖^2)]
  rfl

/-- A Lipschitz estimate uniform in the charged cutoff, using the
Hilbert–Schmidt distance and no restriction on the size of either
matrix. The absolute determinant estimate controls a complex circle
around every point on the real interpolation segment. -/
theorem regularized_det_difference (A B : Mat ι) :
    ‖regularizedDet A-regularizedDet B‖ ≤
      Real.exp ((‖B‖+‖A-B‖+1)^2/2)*‖A-B‖ := by
  by_cases eq : A=B
  · simp [eq]
  let D := A-B
  have nz : 0<‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  let f := fun z : ℂ => regularizedDet (B+z • D)
  have hd : Differentiable ℂ f := by
    simp only [f,regularizedDet,det_apply',trace,Matrix.diag,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  let C := Real.exp ((‖B‖+‖D‖+1)^2/2)
  have bound (x : ℝ) (hx : x∈Set.Ico (0:ℝ) 1) : ‖deriv f (x:ℂ)‖ ≤ C*‖D‖ := by
    have est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=(x:ℂ)) (R:=‖D‖⁻¹)
      (C:=C) (inv_pos.mpr nz) hd.diffContOnCl
    rw [div_inv_eq_mul] at est
    apply est
    intro z hz
    have hdiff : ‖z-(x:ℂ)‖=‖D‖⁻¹ := Metric.mem_sphere.mp hz
    have xx : ‖(x:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2.le
    have zbd : ‖z‖≤‖D‖⁻¹+1 := by
      calc ‖z‖ = ‖z-(x:ℂ)+(x:ℂ)‖ := by rw [sub_add_cancel]
           _ ≤ _ := (norm_add_le ..).trans (add_le_add hdiff.le xx)
    have localBound : ‖B+z • D‖≤‖B‖+‖D‖+1 := by
      have d := norm_add_le B (z • D)
      rw [norm_smul] at d
      have q := mul_le_mul_of_nonneg_right zbd nz.le
      rw [add_mul,inv_mul_cancel₀ nz.ne',one_mul] at q
      linarith only [d,q]
    apply (regularized_det_bound _).trans (Real.exp_le_exp.mpr ?_)
    rw [←frobenius_square]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) localBound 2) (by norm_num)
  have seg := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun x : ℝ => f (x:ℂ)) (f':=fun x : ℝ => deriv f (x:ℂ))
    (fun x _ => (hd (x:ℂ)).hasDerivAt.comp_ofReal.hasDerivWithinAt) bound
  simpa only [f,C,D,Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero,add_sub_cancel] using seg

end UV.WilsonCharge
