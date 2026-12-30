import UV.LogFar

/-! Integrating the moving cap identifies the next logarithmic coefficient with an error of order the reciprocal height. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



def overhead := 16*(π^2/6) + major*(∫ x,normalPacketWeight x)

theorem cube_bound (hL : 2≤L) :
    (level L)^3 ≤ 1+(3*log L+16)/L := by
  have h0 : 0<L := by linarith
  have hr := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
  rw [log_sqrt h0.le] at hr
  have h1 : 0≤log L := log_nonneg (by linarith)
  have hs : (log L/L)^2 ≤ 4/L := by
    rw [div_pow,div_le_div_iff₀ (by positivity) h0]
    have h := pow_le_pow_left₀ h1 (show log L≤ 2*sqrt L by linarith) 2
    rw [mul_pow,sq_sqrt h0.le] at h
    linarith only [mul_le_mul_of_nonneg_right h h0.le]
  have ht := mul_le_mul_of_nonneg_left
    (show log L/L ≤ 1 by rw [div_le_iff₀ h0];linarith [log_le_sub_one_of_pos h0])
    (sq_nonneg (log L/L))
  unfold level
  rw [show (3*log L+16)/L = 3*(log L/L)+4*(4/L) by ring]
  linarith only [ht,hs]

theorem upper_integral (hL : 2≤L) (y : V → V)
    (hi : Integrable (fun x => profile L (‖y x‖^2)))
    (hy : ∀ x, ‖y x-x‖ ≤ 1/L) :
    (∫ x,profile L (‖y x‖^2)) ≤ π^2/6+((π^2/2)*log L+overhead)/L := by
  obtain ⟨hu,he⟩ := cap_integral (level_pos (show 1≤L by linarith))
  have hv := (normal_packet_weight_integrable.const_mul major).div_const L
  have h : (∫ x,profile L (‖y x‖^2)) ≤
      ∫ x : V, cap (level L) x+major*normalPacketWeight x/L :=
    integral_mono hi (hu.add hv) fun x => cap_uniform hL (hy x)
  rw [integral_add hu hv,he, integral_div,integral_const_mul] at h
  unfold overhead
  have H := mul_le_mul_of_nonneg_right (cube_bound hL) (show 0≤π^2/6 by positivity)
  refine h.trans ((add_le_add H le_rfl).trans_eq ?_)
  ring

end UV.LogProfile
