import UV.ContinueFiveBallBessel

/-! Fisher integral of the one-coordinate section of the normal ball.
Both integrations keep the endpoint flux at ±1. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.Recoil
local notation "W" => normalBallSectionWeight

def area (p : ℝ) := ∫ y in (-1:ℝ)..1, W p y
def moment (p : ℝ) := ∫ y in (-1:ℝ)..1, y^2*W p y
def score (p y : ℝ) := -2*p*y/(1-y^2)

theorem recurrence {p : ℝ} (hp : 1<p) :
    area p = 2*p*moment (p-1) := by
  have h (y : ℝ) : HasDerivAt (fun x => x*W p x)
      (W p y - 2*p*(y^2*W (p-1) y)) y := by
    have hd := ((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_id y).pow 2)).rpow_const (p:=p) (Or.inr hp.le)
    convert (hasDerivAt_id y).mul hd using 1
    simp only [normalBallSectionWeight,Pi.sub_apply,Pi.pow_apply,id_eq]
    ring
  have h₀ := (normal_section_weight_continuous (by linarith : 0≤p)).intervalIntegrable
    (μ:=volume) (-1) 1
  have h₁ := ((continuous_id.pow 2).mul
    (normal_section_weight_continuous (by linarith : 0≤p-1))).intervalIntegrable (μ:=volume) (-1) 1
  simp only [id_eq] at h₁
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y) (h₀.sub (h₁.const_mul (2*p)))
  rw [intervalIntegral.integral_sub h₀ (h₁.const_mul (2*p)),intervalIntegral.integral_const_mul] at he
  apply sub_eq_zero.mp
  exact he.trans (by simp [normalBallSectionWeight,zero_rpow (by linarith : p≠0)])

theorem ratio {p : ℝ} (hp : 1<p) :
    area (p-1) = area p + moment (p-1) := by
  unfold area moment
  have h₀ := (normal_section_weight_continuous (by linarith : 0≤p)).intervalIntegrable
    (μ:=volume) (-1) 1
  have h₁ := ((continuous_id.pow 2).mul
    (normal_section_weight_continuous (by linarith : 0≤p-1))).intervalIntegrable (μ:=volume) (-1) 1
  simp only [id_eq] at h₁
  rw [←intervalIntegral.integral_add h₀ h₁]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
  have hz : 0≤1-y^2 := by nlinarith [hy.1,hy.2]
  have ht := rpow_add_one' hz (show p-1+1≠0 by linarith)
  rw [sub_add_cancel] at ht
  simp only [normalBallSectionWeight,ht]
  ring

theorem score_derivative {p : ℝ} (hp : 1<p) (y : ℝ) (hy : |y| < 1) :
    HasDerivAt (W p) (score p y * W p y) y := by
  have hz : 0 < 1-y^2 := by nlinarith [sq_abs y,abs_nonneg y]
  have hd := ((hasDerivAt_const y (1:ℝ)).sub
    ((hasDerivAt_id y).pow 2)).rpow_const (p:=p) (Or.inr hp.le)
  convert hd using 1
  simp only [score,normalBallSectionWeight,Pi.sub_apply,Pi.pow_apply,id_eq,rpow_sub hz,rpow_one]
  ring

theorem fisher {d : ℝ} (hd : 5<d) :
    let p := (d-1)/2
    IntervalIntegrable (fun y => score p y ^ 2 * W p y) volume (-1) 1 ∧
    (∫ y in (-1:ℝ)..1, score p y^2 * W p y) = d*(d-1)/(d-3)*area p := by
  intro p
  have hp : 2<p := by unfold p;linarith
  have eq : EqOn (fun y => score p y^2 * W p y)
      (fun y => 4*p^2*(y^2*W (p-1-1) y)) (uIcc (-1:ℝ) 1) := by
    intro y hy
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
    have hz : 0≤1-y^2 := by nlinarith [hy.1,hy.2]
    dsimp only [score,normalBallSectionWeight]
    rcases hz.eq_or_lt with h|h
    · rw [←h,zero_rpow (by linarith : p-1-1 ≠ 0)];simp
    rw [rpow_sub h,rpow_sub h,rpow_one]; ring
  have hc : Continuous (fun y => 4*p^2*(y^2*W (p-1-1) y)) :=
    continuous_const.mul ((continuous_id.pow 2).mul
    (normal_section_weight_continuous (by linarith : 0≤p-1-1)))
  have hi := hc.intervalIntegrable (μ:=volume) (-1) 1
  constructor
  · apply hi.congr
    intro y hy
    exact (eq (uIoc_subset_uIcc hy)).symm
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const_mul]
  change 4*p^2*moment (p-1-1) = _
  have h₀ := recurrence (by linarith : 1<p)
  have h₁ := recurrence (by linarith : 1<p-1)
  have h₂ := ratio (by linarith : 1<p)
  have h : d=2*p+1 := by unfold p;ring
  rw [h,h₀,show 2*p+1-3=2*(p-1) by ring]
  have hn : p-1 ≠ 0 := by linarith
  rw [div_mul_eq_mul_div,eq_div_iff (by linarith : 2*(p-1)≠0)]
  linear_combination -4*p^2*(h₁-h₂-h₀)

end UV.Recoil
