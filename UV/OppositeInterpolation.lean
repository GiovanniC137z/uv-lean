import UV.OppositeMargins

/-! Trade angular, duration and radial powers on the actual domain r ≥ u^(1/8). -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

theorem retain (hk : 0<k) (hk1 : k<1) (hr : 0<r) (ht : 0<t) :
    ret t r ≤ r^(4*k)*t^(-(2*k)) := by
  have he : r^(4*k)*t^(-(2*k))=(r^4/t^2)^k := by
    rw [Real.div_rpow (by positivity) (by positivity),←rpow_natCast_mul hr.le,
      ←rpow_natCast_mul ht.le,rpow_neg ht.le,div_eq_mul_inv]
    push_cast
    rfl
  rw [he,ret]
  rcases le_total (r^4/t^2) 1 with h|h
  · apply (min_le_right _ _).trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (by positivity) h hk1.le
  exact (min_le_left _ _).trans (one_le_rpow h hk.le)

theorem use_charge (hl : 0<l) (hu : 0<u) (hr : root u<r) :
    1 ≤ u^(-l)*r^(8*l) := by
  have h0 := root_pos hu
  have hr0 := h0.trans hr
  have h : u^l≤r^(8*l) := by
    rw [show 8*l = (↑(8:ℕ):ℝ)*l by norm_num, rpow_natCast_mul hr0.le]
    exact rpow_le_rpow hu.le ((root_pow hu).symm.le.trans (pow_le_pow_left₀ h0.le hr.le _)) hl.le
  rw [rpow_neg hu.le]
  exact (one_le_inv_mul₀ (by positivity)).mpr h

theorem distribute (P : ℝ) (hk : 0<k) (hk1 : k<1) (hl : 0<l)
    (hu : 0<u) (ht : 0<t) (hr : root u<r) :
    1/√t * (r^(-P)*ret t r) ≤ t^(-(1/2+2*k))*u^(-l)*r^(8*l+4*k-P) := by
  have hr0 := (root_pos hu).trans hr
  have hr1 := ret_pos ht hr0
  have h := mul_le_mul (use_charge hl hu hr) (retain hk hk1 hr0 ht) hr1.le
    (by positivity)
  rw [one_mul] at h
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
  rw [sqrt_eq_rpow, one_div,←rpow_neg ht.le,neg_add,rpow_add ht, sub_eq_add_neg,
    rpow_add hr0,rpow_add hr0]
  exact le_of_eq (by ac_rfl)

end UV.OppositeShifts
