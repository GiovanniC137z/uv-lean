import UV.BallOverlapMoment
import UV.BallOverlapBoost

noncomputable section
namespace UV.BallOverlap
open Set Metric Real MeasureTheory Filter
open scoped Topology


theorem normalized {α V : ℝ} (ha : 0≤α) (h : V*normalBallCosine α 0=1) (d : ℝ) :
    deriv^[4] (fun t => V*normalBallCosine α (d*sinh t)) 0 =
    d^2/(2*α+3)*(3*d^2/(2*α+5)-4) := by
  have z : V*moment α 0=1 := by simpa [moment,normalBallCosine] using h
  have b : normalBallCosineCurvature α 0= -moment α 2 := by
    simp [normalBallCosineCurvature,moment,intervalIntegral.integral_neg]
  have c : fourth α 0=moment α 4 := by simp [fourth,moment]
  have h₁ := recursion ha 0
  have h₂ := recursion ha 2
  norm_num at h₁ h₂
  have m₂ : V*moment α 2=1/(2*α+3) := by
    rw [eq_div_iff (by positivity)]
    linear_combination z - V*h₁
  have m₄ : V*moment α 4=3/(2*α+5)/(2*α+3) := by
    rw [div_right_comm,eq_div_iff (by positivity)]
    linear_combination -V*h₂ + 3*m₂
  rw [chain ha,b,c]
  linear_combination d^4*m₄-4*d^2*m₂

theorem overlap (n : ℕ) (d : ℝ) :
    let N : ℝ := ((n+1+1:ℕ):ℝ)
    let k := fun t => (normalShellCharacteristic
      (EuclideanSpace.single (0:Fin (n+1+1)) (d*sinh t))).re
    deriv^[4] k 0 = d^2/(N+2)*(3*d^2/(N+4)-4) := by
  intro N k
  let V := (volume (ball (0:NormalBall (n+1+1)) 1)).toReal⁻¹ *
    volume.real (ball (0:NormalBall (n+1)) 1)
  let α := ((n+1:ℕ):ℝ)/2
  have h : V*normalBallCosine α 0=1 := by
    apply (normal_ball_axis_characteristic n 0).symm.trans
    rw [normal_shell_axis_cosine]
    simp
  have ek : k=fun t => V*normalBallCosine α (d*sinh t) :=
    funext fun t => normal_ball_axis_characteristic n _
  rw [ek,normalized (by unfold α;positivity) h d,
    show 2*α+3=N+2 by unfold α N;push_cast;ring,
    show 2*α+5=N+4 by unfold α N;push_cast;ring]

end UV.BallOverlap
