import UV.LogBall

/-! Retain the logarithm inside the spin factor. The possible loss from the omitted central cell is absorbed by a fixed integrable inverse square. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



theorem lift_large (hL : 2≤L) {x y : V} (hx : 0<‖x‖) (hx' : ‖x‖≤1)
    (hy : ‖y-x‖ ≤ 1/L) (hs : ‖x‖/2 ≤ ‖y‖) :
    1-‖x‖^2+(log L-3-4/‖x‖^2)/L ≤ profile L (‖y‖^2) := by
  have hl : 0<L := by linarith
  have hpos := (half_pos hx).trans_le hs
  have hlog : log L - 4/‖x‖^2 ≤ log (L*‖y‖^2) := by
    have hd := log_le_sub_one_of_pos (show 0 < (‖y‖^2)⁻¹ by positivity)
    rw [log_inv] at hd
    have hh : (‖y‖^2)⁻¹ ≤ 4/‖x‖^2 := by
      rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_le_pow_left₀ (half_pos hx).le hs 2]
    rw [log_mul hl.ne' (by positivity)]
    linarith
  have hy' := (norm_sub_norm_le y x).trans hy
  have hsq : ‖y‖^2 - ‖x‖^2 ≤ 3/L := by
    have hy₂ : ‖y‖ + ‖x‖ ≤ 3 := by
      linarith [show 1/L≤1 by rw [div_le_iff₀ hl];linarith]
    have h := mul_le_mul hy' hy₂ (by positivity) (by positivity)
    rw [show 3/L=1/L*3 by ring]
    linarith only [h]
  unfold profile
  have hv := log_le_log (show 0<L*‖y‖^2*exp (L*(1-‖y‖^2)) by positivity)
    (le_add_of_nonneg_left zero_le_one)
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hv
  have h := (div_le_div_of_nonneg_right hv hl.le)
  apply le_trans _ h
  rw [le_div_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [hlog,(le_div_iff₀ hl).mp hsq]

theorem lift_inside (hL : 2≤L) {x y : V} (hx : 0<‖x‖) (hx' : ‖x‖≤1)
    (hy : ‖y-x‖ ≤ 1/L) :
    1-‖x‖^2+(log L-3-4/‖x‖^2)/L ≤ profile L (‖y‖^2) := by
  have hl : 0<L := by linarith
  rcases le_total (‖x‖/2) ‖y‖ with hs|hs
  · exact lift_large hL hx hx' hy hs
  have hdist : ‖x‖-‖y‖ ≤ 1/L := (norm_sub_norm_le x y).trans (by rwa [norm_sub_rev])
  have ht : ‖x‖ ≤ 2/L := by rw [show 2/L=2*(1/L) by ring];linarith
  have hd : L^2 ≤ 4/‖x‖^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [←mul_pow,mul_comm]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hx.le hl.le) ((le_div_iff₀ hl).mp ht) 2]
  apply le_trans _ (profile_nonneg hl (sq_nonneg _))
  rw [←le_sub_iff_add_le',div_le_iff₀ hl]
  nlinarith only [hd,sq_nonneg (L-1),log_le_sub_one_of_pos hl, mul_nonneg (sq_nonneg ‖x‖) hl.le]

theorem lift_sample (hL : 2≤L) {x y : V} (hx : x ≠ 0) (hy : ‖y-x‖ ≤ 1/L) :
    max (1-‖x‖^2) 0 + ((log L-3)*window 1 x - 4*exp 2*photon 1 x)/L ≤ profile L (‖y‖^2) := by
  have hl : 0<L := by linarith
  have hp := norm_pos_iff.mpr hx
  unfold window
  split
  · rename_i hx'
    have he : 4 / ‖x‖^2 ≤ 4 * exp 2 * photon 1 x := by
      unfold photon
      rw [←mul_div_assoc,mul_assoc,←exp_add]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (one_le_exp (by linarith))) (by positivity)
    rw [max_eq_left (by nlinarith only [(pow_le_one₀ hp.le hx' : ‖x‖^2≤1)] : 0≤1-‖x‖^2),mul_one]
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_left he _) hl.le)) (lift_inside hL hp hx' hy)
  rename_i h
  have hn : 0 ≤ photon 1 x := by unfold photon; positivity
  rw [max_eq_right (by nlinarith : 1-‖x‖^2 ≤ 0),mul_zero,zero_add,zero_sub]
  exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hl.le).trans
    (profile_nonneg hl (sq_nonneg _))

end UV.LogProfile
