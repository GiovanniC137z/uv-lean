import UV.ContinueFiveBallSharp

noncomputable section
namespace UV.BallOverlap
open Set Metric Real MeasureTheory Filter
open scoped Topology


open private normal_interval_deriv from UV.ContinueFiveBallBessel

def third (α a : ℝ) := ∫ t in (-1:ℝ)..1,t^3*normalBallSectionWeight α t*sin (a*t)
def fourth (α a : ℝ) := ∫ t in (-1:ℝ)..1,t^4*normalBallSectionWeight α t*cos (a*t)

theorem jets {α : ℝ} (ha : 0≤α) (a : ℝ) :
    HasDerivAt (normalBallCosineCurvature α) (third α a) a ∧
    HasDerivAt (third α) (fourth α a) a := by
  let w := normalBallSectionWeight α
  have hw : Continuous w := normal_section_weight_continuous ha
  let F := fun a t : ℝ => -(t^2)*w t*cos (a*t)
  let G := fun a t : ℝ => t^3*w t*sin (a*t)
  let H := fun a t : ℝ => t^4*w t*cos (a*t)
  have hF (b : ℝ) : Continuous (F b) := by dsimp [F];fun_prop
  have hG (b : ℝ) : Continuous (G b) := by dsimp [G];fun_prop
  have hH (b : ℝ) : Continuous (H b) := by dsimp [H];fun_prop
  constructor
  · apply normal_interval_deriv F G (fun t => |t^3*w t|) hF hG (by fun_prop) _ _ a
    · intro b t
      unfold G
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · intro b t
      convert ((((hasDerivAt_id b).mul_const t).cos).const_mul (-(t^2)*w t)) using 1
      dsimp [G,id];ring
  · apply normal_interval_deriv G H (fun t => |t^4*w t|) hG hH (by fun_prop) _ _ a
    · intro b t
      unfold H
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · intro b t
      convert ((((hasDerivAt_id b).mul_const t).sin).const_mul (t^3*w t)) using 1
      dsimp [H,id];ring

end UV.BallOverlap
