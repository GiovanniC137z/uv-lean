import UV.InducedDiracReadout

/-! The charged-coordinate change and its contribution to the
linear vertex. The two opposite Jacobians cancel for every source
matrix, including singular matrices. -/
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace UV.SoftMass.Vertex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def restore (X D V : Matrix ι ι ℂ) (s : ℂ) :=
  exp ℂ (s • X) * (D+s • V) * exp ℂ (s • (-X))

theorem opposite_change (X : Matrix ι ι ℂ) (s : ℂ) :
    exp ℂ (s • (-X)) * exp ℂ (s • X) = 1 := by
  rw [smul_neg,←exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]

theorem restore_det (X D V : Matrix ι ι ℂ) (s : ℂ) :
    (restore X D V s).det = (D+s • V).det := by
  rw [restore,det_mul,det_mul,mul_comm _ (det (exp ℂ (s • (-X)))),←mul_assoc,
    ←det_mul,opposite_change,det_one,one_mul]

theorem restore_deriv (X D V : Matrix ι ι ℂ) :
    HasDerivAt (restore X D V) (X*D-D*X+V) 0 := by
  have h : HasDerivAt (fun s : ℂ => D+s • V) V 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const V).const_add D
  have e := ((hasDerivAt_exp_smul_const X (0:ℂ)).mul h).mul
    (hasDerivAt_exp_smul_const (-X) (0:ℂ))
  apply e.congr_deriv
  simp only [Pi.mul_apply,zero_smul,exp_zero,one_mul,mul_one,add_zero,mul_neg]
  abel

/-- Both sources transform along with the carrier matrix. The open
readout therefore agrees on the whole invertible chart. -/
theorem transported_sources {b : Type} {D S : Matrix ι ι ℂ} (h : D*S=1)
    (X : Matrix ι ι ℂ) (s : ℂ) (T : Matrix b ι ℂ) (U : Matrix ι b ℂ) :
    let M := exp ℂ (s • X)
    let N := exp ℂ (s • (-X))
    (T*N)*(M*D*N)⁻¹*(M*U) = T*S*U := by
  intro M N
  have hN : N*M=1 := opposite_change X s
  have hM : M*N=1 := Matrix.mul_eq_one_comm.mp hN
  have he : (M*D*N)*(M*S*N)=1 := by
    rw [←mul_assoc,←mul_assoc,mul_assoc (M*D) N M,hN,mul_one,
      mul_assoc M D S,h,mul_one,hM]
  rw [Matrix.inv_eq_right_inv he, ←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc T N M,hN,Matrix.mul_one,Matrix.mul_assoc (T*S) N M,hN,Matrix.mul_one]

end UV.SoftMass.Vertex
