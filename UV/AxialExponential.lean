import UV.AxialCuspScale

/-! Two uniform exponential estimates for any nonzero mode. The paired sign estimate is quadratic in the displacement. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


theorem exp_shift (x y : ℝ) : |exp (-x)-exp (-y)|≤|x-y| * exp (-(min x y)) := by
  wlog h : x≤y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x y,min_comm]
    exact this _ _ (le_of_not_ge h)
  rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonpos (sub_nonpos.mpr h)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [←exp_add,show x-y + -x = -y by ring] at hh
  linarith

theorem exp_cost (v : ℝ) : v*exp (-v)≤1 := by
  rw [exp_neg,←div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp v])

theorem exp_lip (ht : 0≤t) {j : ℝ} (hj : 0 < |j|) (hd : |j| /2≤d) (hb : |j| /2≤b) :
    |exp (-d*t)-exp (-b*t)|≤(4* |d-b| / |j|)*exp (-(|j| /4)*t) := by
  let v := |j| /4*t
  rw [neg_mul,neg_mul]
  refine (exp_shift _ _).trans ?_
  rw [←sub_mul,abs_mul,abs_of_nonneg ht]
  have h : exp (-(min (d*t) (b*t)))≤exp (-v)*exp (-v) := by
    rw [←exp_add,exp_le_exp]
    have hm := le_min (mul_le_mul_of_nonneg_right hd ht) (mul_le_mul_of_nonneg_right hb ht)
    unfold v
    linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  calc
    _ = (4* |d-b| / |j|)*exp (-(|j| /4)*t)*(v*exp (-v)) := by
      rw [neg_mul]
      change _ = _ * exp (-v)*_
      unfold v
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (exp_cost v)

theorem shift_lip (ht : 0≤t) (hd : 0 < |d|) (hb : |b|≤|d| /2) :
    |exp (-|d| * t)-exp (-|d-b| * t)| ≤
      (4* |b| / |d|)*exp (-(|d| /4)*t) := by
  have h : |(|d| - |d-b|)|≤|b| := by
    simpa using abs_abs_sub_abs_le_abs_sub d (d-b)
  have hm := (abs_le.mp h).2
  refine (exp_lip ht hd (by linarith) (by linarith)).trans ?_
  gcongr

end UV.AxialGreen
