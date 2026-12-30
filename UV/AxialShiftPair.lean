import UV.AxialExponential

/-! The nonzero sectors cancel their linear response to opposite shifts. The proof uses an exact exponential square. -/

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


theorem shift_midpoint (hd : |b|≤|d| /2) : |d-b| + |d- -b|=2* |d| := by
  rcases le_total d 0 with h|h
  · rw [abs_of_nonpos h] at hd
    have hb := abs_le.mp hd
    rw [abs_of_nonpos (show d-b≤0 by linarith),abs_of_nonpos (show d- -b≤0 by linarith),
      abs_of_nonpos h]
    ring
  rw [abs_of_nonneg h] at hd
  have hb := abs_le.mp hd
  rw [abs_of_nonneg (show 0≤d-b by linarith),abs_of_nonneg (show 0≤d- -b by linarith),
      abs_of_nonneg h]
  ring

theorem shift_pair (ht : 0≤t) (hd : 0 < |d|) (hb : |b|≤|d| /2) :
    |exp (-|d-b| * t)+exp (-|d- -b| * t)-2*exp (-|d| * t)| ≤
      (64*b^2/d^2)*exp (-(|d| /4)*t) := by
  have h (a : ℝ) (ha : |a|≤|d| /2) : |d| /2≤|d-a| := by
    have h' : |(|d| - |d-a|)|≤|a| := by simpa using abs_abs_sub_abs_le_abs_sub d (d-a)
    linarith [(abs_le.mp h').2]
  have hp := exp_lip (show 0≤t/2 by positivity) hd (h b hb) (h (-b) (by simpa using hb))
  have eq (x : ℝ) : exp (-x*(t/2))^2=exp (-x*t) := by rw [sq,←exp_add];ring_nf
  have ec : exp (-|d-b| * (t/2))*exp (-|d- -b| * (t/2))=exp (-|d| * t) := by
    rw [←exp_add,←add_mul,←neg_add,shift_midpoint hb]
    ring_nf
  have hm : |(|d-b| - |d- -b|)|≤2 * |b| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
      rw [show d-b-(d- -b) = -(2*b) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])
  let x := exp (-|d-b| * (t/2))-exp (-|d- -b| * (t/2))
  have ha : |x| ≤ (4*(2 * |b|)/ |d|)*exp (-(|d| /4)*(t/2)) := hp.trans (by gcongr)
  have hh := pow_le_pow_left₀ (abs_nonneg x) ha 2
  rw [sq_abs,mul_pow,eq] at hh
  have he : x^2=exp (-|d-b| * t)+exp (-|d- -b| * t)-2*exp (-|d| * t) := by
    unfold x
    rw [sub_sq,eq,eq, mul_assoc,ec]
    ring
  rw [←he,abs_of_nonneg (sq_nonneg _)]
  simpa only [div_pow,mul_pow,sq_abs,show (4:ℝ)^2 * (2^2*b^2)=64*b^2 by ring] using hh

end UV.AxialGreen
