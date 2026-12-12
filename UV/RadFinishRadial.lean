import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact core identity giving the 2/r² potential in the unweighted
quartic collar. The spectator Hilbert space may carry the angular variable
and any unblocked occupations. No inner boundary term is dropped. -/

noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

namespace UV.RadFinish

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_unitary (ψ : ℝ → E) (r : ℝ) : ‖r^2 • ψ r‖^2 = r^4 * ‖ψ r‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem radial_core {ψ ψ' : ℝ → E} (h : ∀ r, HasDerivAt ψ (ψ' r) r)
    (hc : Continuous ψ') (wall : ψ 1 = 0) :
    let u := fun r : ℝ => r^2 • ψ r
    (∫ r in (0:ℝ)..1, ‖deriv u r‖^2 + 2 * (‖u r‖^2 / r^2)) =
      ∫ r in (0:ℝ)..1, r^4 * ‖ψ' r‖^2 := by
  intro u
  have c : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (h r).continuousAt
  let K := fun r : ℝ => r^4 * ‖ψ' r‖^2
  let D := fun r : ℝ => 3*r^2*‖ψ r‖^2+r^3*(2*⟪ψ r,ψ' r⟫)
  have ck : Continuous K := by dsimp [K]; fun_prop
  have cd : Continuous D := by dsimp [D]; fun_prop
  have der (r : ℝ) : HasDerivAt (fun s => s^3*‖ψ s‖^2) (D r) r := by
    convert ((hasDerivAt_pow 3 r).mul (h r).norm_sq) using 1
  have net := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun r _ => der r) (cd.intervalIntegrable _ _)
  simp [wall] at net
  have he (r : ℝ) :
      ‖deriv u r‖^2 + 2*(‖u r‖^2 / r^2) = K r + 2*D r := by
    have hu : HasDerivAt u ((2*r) • ψ r + r^2 • ψ' r) r := by
      simpa [u,add_comm] using (hasDerivAt_pow 2 r).smul (h r)
    have hp : ‖u r‖^2 / r^2 = r^2 * ‖ψ r‖^2 := by
      rw [radial_unitary]
      by_cases hz : r = 0
      · simp [hz]
      field_simp
    rw [hu.deriv,hp,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs]
    unfold K D
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (ck.intervalIntegrable _ _) ((cd.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,net,mul_zero,add_zero]

end UV.RadFinish
