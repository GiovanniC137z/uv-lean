import UV.OppositeDominant

/-! An explicit mass floor on the shell [r,2r] when u≤r^8 and v≤z². The choices z=r and z=1 detect different obstructions. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

variable {z : ℝ}

def c (P : ℝ) := (2:ℝ)^(-P)/8
theorem c_pos (P : ℝ) : 0<c P := by unfold c;positivity

theorem shell_price (hp : 0≤P) (hr : r∈Ioc (0:ℝ) (1/8)) (hz : r≤z)
    (hu : u∈Ioo (0:ℝ) (r^8)) (hv : v∈Ioo (0:ℝ) (z^2)) :
    ENNReal.ofReal (c P*r^(5-P)/z^5) ≤ price P u v := by
  have hr0 := hr.1
  have hz0 := hr0.trans_le hz
  have ht := add_pos hu.1 hv.1
  have hrt : root u ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) hr0.le (by rw [root_pow hu.1]; exact hu.2.le)
  have ht' : u+v≤2*z^2 := by
    have h1 := pow_le_pow_of_le_one hr0.le (by linarith [hr.2] : r≤1) (show 2≤8 by decide)
    linarith [hu.2,hv.2,pow_le_pow_left₀ hr0.le hz 2]
  have hs : √(u+v)≤2*z := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt ht.le]
    nlinarith
  have he : r^4/(4*z^4) ≤ ret (u+v) r := by
    apply le_min
    · apply (div_le_one (by positivity)).mpr
      linarith [pow_le_pow_left₀ hr0.le hz 4,show 0≤z^4 by positivity]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (pow_le_pow_left₀ ht.le ht' 2).trans_eq (by ring)
  have hR := ret_pos ht hr0
  apply le_trans _ (mul_le_mul' le_rfl (ann_piece hp ht hr0 hrt hr.2))
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul (one_div_le_one_div_of_le (sqrt_pos.mpr ht) hs)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hr0.le)
    (by positivity) (by positivity))
  rw [c,mul_rpow (by norm_num : (0:ℝ)≤2) hr0.le,sub_eq_add_neg,rpow_add hr0,
    show (5:ℝ)=↑(5:ℕ) by norm_num,rpow_natCast]
  exact le_of_eq (by field_simp;ring)

end UV.OppositeShifts
