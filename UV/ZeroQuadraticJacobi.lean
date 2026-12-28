import UV.ZeroRealJacobi

/-! The connected second response of a finite Wilson compression
is one second mark minus the two sewn first marks. -/

noncomputable section
open Matrix Filter UV.MaxwellTranslation
open scoped Matrix.Norms.Frobenius Topology
namespace UV.ThermalTrace

set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B : ℝ → Matrix ι ι ℂ} {H : Matrix ι ι ℂ} {t : ℝ}

def sewn (Q J K : Matrix ι ι ℂ) := (Q*K).trace - (Q*J*(Q*J)).trace

theorem hessian (d : ∀ s, HasDerivAt A (B s) s)
    (e : HasDerivAt B H 0) (h : ∀ s, IsUnit (A s)) :
    connected (fun s => (A s).det) = sewn (A 0)⁻¹ (B 0) H := by
  let D := fun s => (A s).det
  let R := fun s => ((A s)⁻¹ * B s).trace
  have hn (s) : D s ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp (h s)).ne_zero
  have hd (s) : HasDerivAt D (D s * R s) s := by
    have hh : deriv D s / D s = R s := jacobi_ratio (d s)
    refine ((real_jacobi (d s)).differentiableAt.hasDerivAt).congr_deriv ?_
    exact ((div_eq_iff (hn s)).mp hh).trans (mul_comm ..)
  have hr : HasDerivAt R (sewn (A 0)⁻¹ (B 0) H) 0 := by
    refine (trace_path ((matrix_inverse_path (d 0) (h 0)).fun_mul e)).congr_deriv ?_
    rw [neg_mul,Matrix.trace_add,Matrix.trace_neg,sewn,mul_assoc ((A 0)⁻¹ * B 0)]
    ring
  have hf : deriv D = D * R := funext fun s => (hd s).deriv
  have hh := ((hd 0).mul hr).deriv
  change iteratedDeriv 2 D 0 / D 0 - (iteratedDeriv 1 D 0 / D 0)^2 = _
  rw [show iteratedDeriv 2 D = deriv (deriv D) by
        rw [iteratedDeriv_succ,iteratedDeriv_one],
    iteratedDeriv_one,hf,hh,Pi.mul_apply]
  have hu := hn 0
  field_simp
  ring

end UV.ThermalTrace