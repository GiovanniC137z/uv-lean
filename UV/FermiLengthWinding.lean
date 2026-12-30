import UV.FermiLengthTheta
import UV.FermiLengthLog

/-! Absolute winding estimates. The damping at zero is independent
of length, angle and mass. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

def shell (h : ℝ) := 128 + 8*(8*π/h^2)^2
def off (h t θ : ℝ) (n : Grid) := if n = 0 then 0 else wind h t θ n

theorem shell_pos (h : ℝ) : 0 < shell h := by unfold shell; positivity

theorem grid_bound {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    (∑' n, exp (-(h^2/(8*t))*sq n)) ≤ shell h*(1+t^2) := by
  refine (gauss_grid (by positivity : 0 < h^2/(8*t))).2.trans ?_
  let x := √(π/(h^2/(8*t)))
  have e : x^2 = 8*π/h^2*t := by
    unfold x
    rw [sq_sqrt (by positivity)]
    field_simp
  calc
    (2+x)^4 = ((2+x)^2)^2 := by ring
    _ ≤ (2*(4+x^2))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x-2)]) _
    _ ≤ 128+8*(x^2)^2 := by nlinarith [sq_nonneg (4-x^2)]
    _ ≤ _ := by
      rw [e,mul_pow]
      unfold shell
      nlinarith [sq_nonneg (8*π/h^2),sq_nonneg t]

theorem off_envelope {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) (n : Grid) :
    ‖off h t θ n‖ ≤ exp (-h^2/(8*t))*exp (-(h^2/(8*t))*sq n) := by
  by_cases hn : n = 0
  · rw [off,if_pos hn,norm_zero]
    positivity
  rw [off,if_neg hn,wind,amplitude,norm_mul,norm_of_nonneg (exp_pos _).le,norm_eq_abs,← exp_add]
  refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
  rw [exp_le_exp]
  field_simp
  nlinarith [gap hn]

theorem trace_error {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (θ : ℝ) :
    |trace h t θ-volumeFactor h/t^2| ≤ volumeFactor h/t^2 *
      (exp (-h^2/(8*t))*(shell h*(1+t^2))) := by
  have hd : Summable (fun n => exp (-h^2/(8*t))*exp (-(h^2/(8*t))*sq n)) :=
    (gauss_grid (by positivity : 0 < h^2/(8*t))).1.mul_left _
  have ho : Summable (fun n => ‖off h t θ n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (off_envelope hh ht θ) hd
  have H : |∑' n, off h t θ n| ≤ exp (-h^2/(8*t)) * (shell h*(1+t^2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ho).trans ((ho.tsum_le_tsum
      (off_envelope hh ht θ) hd).trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (grid_bound hh ht) (exp_pos _).le
  have e : ∑' n, off h t θ n = (∑' n, wind h t θ n) - 1 := by
    have hs := (wind_modes hh ht θ).summable
    have z : wind h t θ 0 = 1 := by simp [wind,amplitude,sq]
    have p : off h t θ = fun n => wind h t θ n - (if n = 0 then 1 else 0) := by
      funext n
      by_cases hn : n = 0 <;> simp [hn,off,z]
    rw [p,hs.tsum_sub (hasSum_ite_eq (0:Grid) (1:ℝ)).summable]
    simp
  rw [e] at H
  rw [poisson hh ht,← mul_sub_one,abs_mul,abs_of_nonneg (by unfold volumeFactor; positivity :
    0 ≤ volumeFactor h/t^2)]
  exact mul_le_mul_of_nonneg_left H (by unfold volumeFactor; positivity)

end UV.Length
