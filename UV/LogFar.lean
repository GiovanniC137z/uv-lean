import UV.LogCap

/-! A uniform integrable error for the moving cap, including samples in the far Gaussian tail. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



theorem far_scalar (hL : 2≤L) {s : ℝ} (hs : 2≤s) :
    profile L s ≤ (s*exp (1-s))/L := by
  have h0 : 0<L := by linarith
  have hs0 : 0<s := by linarith
  have he : L*exp (L*(1-s)) ≤ exp (1-s) := by
    rw [←exp_log h0,←exp_add,exp_le_exp,exp_log h0]
    nlinarith only [log_le_sub_one_of_pos h0,
      mul_nonneg (show 0≤L-1 by linarith) (show 0≤s-2 by linarith)]
  apply div_le_div_of_nonneg_right _ h0.le
  linarith only [log_le_sub_one_of_pos (show 0<1+L*s*exp (L*(1-s)) by positivity),
    mul_le_mul_of_nonneg_left he hs0.le]

def major := (24*exp 1+14)*3^6

theorem cap_uniform (hL : 2≤L) {x y : V} (hy : ‖y-x‖ ≤ 1/L) :
    profile L (‖y‖^2) ≤ cap (level L) x + major*normalPacketWeight x /L := by
  have h0 : 0<L := by linarith
  by_cases h : ‖x‖≤2
  · refine (cap_near hL hy h).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ h0.le))
    unfold normalPacketWeight major
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hn := pow_le_pow_left₀ (by positivity : 0≤1+‖x‖) (show 1+‖x‖≤3 by linarith) 6
    linarith only [hn,exp_pos 1]
  have hx : 1/L≤1/2 := one_div_le_one_div_of_le (by norm_num) hL
  have hxy : ‖x‖-‖y‖ ≤ 1/2 :=
    (norm_sub_norm_le x y).trans (by rw [norm_sub_rev]; exact hy.trans hx)
  let s := ‖y‖^2
  have hs : 2≤s := by dsimp [s];nlinarith [sq_nonneg (‖y‖-3/2)]
  have hsp : 0<s := by linarith
  have hfac := pow_div_factorial_le_exp s hsp.le 4
  norm_num [Nat.factorial] at hfac
  have he : s*exp (1-s)*s^3 ≤ 24*exp 1 := by
    rw [exp_sub]
    field_simp
    linarith only [hfac]
  have hys := pow_le_pow_left₀ (by positivity : 0≤1+‖x‖) (show 1+‖x‖ ≤ 3*‖y‖ by linarith) 6
  refine (far_scalar hL hs).trans (le_add_of_nonneg_of_le (le_max_right ..)
    (div_le_div_of_nonneg_right ?_ h0.le))
  unfold normalPacketWeight major
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (s*exp (1-s))*(3*‖y‖)^6 := mul_le_mul_of_nonneg_left hys (by positivity)
    _ = (s*exp (1-s)*s^3)*3^6 := by dsimp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end UV.LogProfile
