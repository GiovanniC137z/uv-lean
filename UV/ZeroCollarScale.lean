import UV.ZeroCollarProxy
import Mathlib.Analysis.Real.Pi.Bounds

/-! At time s⁸ use the ceiling of s⁻² subdivisions. The scaled error is at most 9s, simultaneously at every real angular shift. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {s x : ℝ}

def constant := (√(4*π))⁻¹

theorem constant_pos : 0<constant := by unfold constant;positivity

theorem constant_bound : constant≤1 := by
  apply inv_le_one_of_one_le₀
  exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])

theorem free_scale (hs : 0<s) : free (s^8)=constant/s^4 := by
  rw [free,constant,show s^8=(s^4)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  simp [div_eq_mul_inv,mul_comm]

theorem free_scale_bound (hs : 0<s) : free (s^8)≤1/s^4 := by
  rw [free_scale hs]
  exact div_le_div_of_nonneg_right constant_bound (by positivity)

theorem scaled_error (B : Tower x) (hx : 0≤x) (hs : 0<s) (hu : s≤1) :
    |s^3*B.trace (s^8)-s^3*proxy x (s^8)|≤9*s := by
  let n := ⌈1/s^2⌉₊
  have hn : 0<n := Nat.ceil_pos.mpr (by positivity)
  have hl : 1/s^2≤(n:ℝ) := Nat.le_ceil _
  have hhi : (n:ℝ)≤2/s^2 := by
    have hh : 1≤1/s^2 := (le_div_iff₀ (by positivity : 0<s^2)).mpr
      (by rw [one_mul];exact pow_le_one₀ hs.le hu)
    have h := Nat.ceil_lt_add_one (by positivity : 0≤1/s^2)
    unfold n
    rw [show (2:ℝ)/s^2=1/s^2+1/s^2 by ring]
    linarith
  have hpTime : 0<s^8 := by positivity
  have hf := free_scale_bound hs
  have hm : free (s^8)/n≤1/s^2 := by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ))).mpr
    apply hf.trans
    exact (show (1:ℝ)/s^4=(1/s^2)*(1/s^2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hl (by positivity))
  have hw : √(s^8*2)≤2*s^4 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [pow_nonneg hs.le 8]⟩
  have hb : free (s^8)*(2*√(s^8*2))≤4 := by
    apply (mul_le_mul hf (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)).trans_eq
    field_simp
    norm_num
  have hg := (abs_sub_le (B.trace (s^8)) (simpleTrace x (s^8)) (proxy x (s^8))).trans
    (add_le_add (bracket B hx hpTime hn) ((abs_sub_comm ..).trans_le
      (drop_inverse_square hx hpTime)))
  have h₀ : |B.trace (s^8)-proxy x (s^8)|≤5/s^2+4 := by
    simp only [div_eq_mul_inv] at hg hm hhi hb ⊢
    linarith only [hg,hm,hhi,hb]
  rw [←mul_sub,abs_mul,abs_of_pos (pow_pos hs 3)]
  apply (mul_le_mul_of_nonneg_left h₀ (by positivity : 0≤s^3)).trans
  rw [show s^3*(5/s^2+4)=5*s+4*s^3 by field_simp]
  have hs₂ : s^2≤1 := pow_le_one₀ hs.le hu
  nlinarith [mul_le_mul_of_nonneg_left hs₂ hs.le]

end UV.QuarticTrace