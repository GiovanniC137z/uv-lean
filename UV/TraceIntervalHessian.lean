import UV.TraceInterval

/-! Differentiating the energy with respect to both endpoint data. -/
noncomputable section
namespace UV.TraceInterval
open Real Matrix
open scoped Matrix
variable {L k:ℝ}

theorem endpoint_derivative (hL:0<L) (hk:0<k) (v w:Endpoints) :
    HasDerivAt (fun t:ℝ=>energy L k (v+t • w)) (w ⬝ᵥ (hessian L k *ᵥ v)) 0 := by
  let A := w ⬝ᵥ (hessian L k *ᵥ v)
  have e : (fun t:ℝ=>energy L k (v+t • w)) =
      fun t:ℝ=>energy L k v+t*A+t^2*energy L k w := by
    funext t
    simp only [A,boundary_energy hL hk]
    simp [hessian,marked,dotProduct,mulVec,Fin.sum_univ_two]
    ring
  rw [e]
  convert ((((hasDerivAt_id' (0:ℝ)).mul_const A).const_add (energy L k v)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (energy L k w))) using 1
  simp [A]

theorem endpoint_hessian (hL:0<L) (hk:0<k) (v w z:Endpoints) :
    deriv (fun s:ℝ=>deriv (fun t:ℝ=>energy L k (v+s • z+t • w)) 0) 0 =
      w ⬝ᵥ (hessian L k *ᵥ z) := by
  simp_rw [fun s:ℝ => (endpoint_derivative hL hk (v+s • z) w).deriv]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _).deriv.trans (one_mul _)

end UV.TraceInterval
