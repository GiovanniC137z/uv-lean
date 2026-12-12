import UV.ShellRotationChart
noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Set Metric Real Filter
open scoped Topology
variable {n : ℕ} {φ : ℝ → ℝ}

/-- Coordinates along the signed shell axis and the signed tangent.
The probe rotates oppositely to the axis of the hemisphere. -/
def probe (φ : ℝ → ℝ) (z : ℝ) (x : BallSpace n) :=
  φ (radius x*cos z - x 0*sin z)

def weight (φ : ℝ → ℝ) (θ : ℝ) (y : Rest n) := radius y*φ (radius y*cos θ)

theorem slice_angle (hp : Continuous φ) (z : ℝ) {y : Rest n} (hy : y ∈ disk n) :
    (∫ u in -(radius y)..radius y, probe φ z ((split n).symm (u,y))) =
      ∫ θ in z-π/2..z+π/2, cos (θ-z)*weight φ θ y := by
  let f (θ : ℝ) := radius y * sin (θ-z)
  let g (u : ℝ) := φ (√(1-(u^2+‖y‖^2))*cos z - u*sin z)
  have he (u : ℝ) : probe φ z ((split n).symm (u,y)) = g u := by
    have h0 : (split n).symm (u,y) 0 = u :=
      congrArg Prod.fst ((split n).apply_symm_apply (u,y))
    rw [probe,radius,h0,split_norm,MeasurableEquiv.apply_symm_apply]
  simp_rw [he]
  have hder (θ : ℝ) : HasDerivAt f (radius y * cos (θ-z)) θ := by
    simpa [f] using (((hasDerivAt_id' θ).sub_const z).sin.const_mul (radius y))
  have hz := intervalIntegral.integral_comp_mul_deriv
    (a:=z-π/2) (b:=z+π/2) (fun θ _ => hder θ) (by fun_prop) (by unfold g; fun_prop : Continuous g)
  have h1 : f (z-π/2) = -radius y := by
    unfold f
    rw [show z-π/2-z = -(π/2) by ring,sin_neg,sin_pi_div_two]; ring
  have h2 : f (z+π/2) = radius y := by simp [f]
  rw [h1,h2] at hz
  rw [← hz]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hθ.1] : -(π/2) ≤ θ-z) (by linarith [hθ.2])
  have hy' := mem_closedBall_zero_iff.mp hy
  have hr : 0 ≤ radius y := sqrt_nonneg _
  have hr2 : radius y^2 = 1-‖y‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hx : √(1-(f θ^2+‖y‖^2)) = radius y*cos (θ-z) := by
    rw [← Real.sqrt_sq (mul_nonneg hr hc)]
    congr 1
    unfold f
    linear_combination -hr2 - (radius y)^2*(sin_sq_add_cos_sq (θ-z))
  simp only [Function.comp_apply,g,hx,weight,f]
  rw [show radius y*cos (θ-z)*cos z-radius y*sin (θ-z)*sin z = radius y*cos θ by
    rw [mul_assoc,mul_assoc,← mul_sub,← Real.cos_add,sub_add_cancel]]
  ring

end UV.ShellTailTest
