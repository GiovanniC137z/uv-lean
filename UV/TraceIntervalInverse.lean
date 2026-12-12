import UV.TraceInterval
/-! The physical endpoint covariance includes both self-contractions. -/
noncomputable section
namespace UV.TraceInterval
open Real Matrix Filter Set
open scoped Matrix Topology

def green (L k:ℝ) : Block :=
  (L/k/sinh (L*k)) • !![cosh (L*k),(1:ℝ);1,cosh (L*k)]

variable {L k : ℝ}

theorem endpoint_inverse (hL:0<L) (hk:0<k) :
    (hessian L k)⁻¹ = green L k := by
  have h := sinh_pos_iff.mpr (mul_pos hL hk)
  have c := cosh_pos (L*k)
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessian,marked,green,hop,diagonal,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> linarith only [cosh_sq_sub_sinh_sq (k*L),cosh_sq_sub_sinh_sq (L*k)]

def covariance (L k:ℝ) (v:Endpoints) := v ⬝ᵥ ((hessian L k)⁻¹ *ᵥ v)

theorem endpoint_covariance (hL:0<L) (hk:0<k) (v:Endpoints) :
    covariance L k v = L/k*((v 0^2+v 1^2)*(cosh (L*k)/sinh (L*k))+
      2*v 0*v 1*(sinh (L*k))⁻¹) := by
  rw [covariance,endpoint_inverse hL hk]
  simp [green,mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem relative_determinant (hL:0<L) (hk:0<k) (z:ℝ) :
    (marked L k z).det/(marked L k 0).det = 1-z^2*hop L k^2 := by
  have h := sinh_pos_iff.mpr (mul_pos hL hk)
  have c := cosh_pos (L*k)
  have a : 0<diagonal L k := by unfold diagonal;positivity
  rw [marked_determinant,marked_determinant]
  simp [a.ne']

theorem offdiagonal_decay (L k:ℝ) :
    0<hop L k ∧ hop L k ≤ 2*exp (-(L*k)) := by
  have p := cosh_pos (L*k)
  refine ⟨inv_pos.mpr p,?_⟩
  rw [hop,inv_le_iff_one_le_mul₀ p,cosh_eq,exp_neg]
  field_simp
  nlinarith [exp_pos (-(L*k)),exp_pos (L*k)]

end UV.TraceInterval
