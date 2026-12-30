import UV.ContinueFiveBallSharp

noncomputable section
namespace UV.BallOverlap
open Set Metric Real MeasureTheory Filter
open scoped Topology


def moment (α : ℝ) (k : ℕ) := ∫ t in (-1:ℝ)..1,t^k*normalBallSectionWeight α t

theorem recursion {α : ℝ} (ha : 0≤α) (k : ℕ) :
    (k+1:ℝ)*moment α k = (k+1+2*(α+1))*moment α (k+2) := by
  let F := fun t : ℝ => t^(k+1)*normalBallSectionWeight (α+1) t
  let G := fun j (t : ℝ) => t^(j:ℕ)*normalBallSectionWeight α t
  let D := fun t => (k+1:ℝ)*G k t - (k+1+2*(α+1))*G (k+2) t
  have hw := normal_section_weight_continuous ha
  have h (j) : Continuous (G j) := by dsimp [G];fun_prop
  have ii : Continuous D := (continuous_const.mul (h _)).sub (continuous_const.mul (h _))
  have dr (t : ℝ) (ht : t∈uIcc (-1:ℝ) 1) : HasDerivAt F (D t) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
    have hq : 0≤1-t^2 := by nlinarith [ht.1,ht.2]
    have d := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).rpow_const
      (p:=α+1) (Or.inr (by linarith))
    convert ((hasDerivAt_id t).pow (k+1)).mul d using 1
    dsimp [D,F,G,normalBallSectionWeight,id]
    rw [add_sub_cancel_right,Real.rpow_add_one' hq (by linarith)]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt dr (ii.intervalIntegrable ..)
  have endp : F 1-F (-1)=0 := by simp [F,normalBallSectionWeight,Real.zero_rpow (by linarith : α+1≠0)]
  rw [endp] at H
  unfold D at H
  rw [intervalIntegral.integral_sub ((continuous_const.mul (h _)).intervalIntegrable ..)
    ((continuous_const.mul (h _)).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sub_eq_zero] at H
  exact H

end UV.BallOverlap
