import UV.HeatLinkDeterminantProfile
import UV.ContinueNormalLatticePackets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform integrability of the rescaled free determinant, including
samples displaced within shrinking reciprocal-lattice cells. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace UV.HeatLinkDeterminant

theorem profile_packet {L : ℝ} (hL : 1≤L) (x y : OSFourSpace) (he : ‖x-y‖≤1) :
    profile L (‖x‖^2) ≤ (24*exp 1+10)*3^6*normalPacketWeight y := by
  have hpos := zero_lt_one.trans_le hL
  have hx : ‖x‖ ≤ 1+‖y‖ := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    linarith
  have hy : ‖y‖ ≤ 1+‖x‖ := by
    calc
      _ = ‖y-x+x‖ := by rw [sub_add_cancel]
      _ ≤ _ := by linarith [norm_add_le (y-x) x,norm_sub_rev y x]
  unfold normalPacketWeight
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h₂ : ‖y‖ ≤ 2
  · have hp := profile_upper hpos (sq_nonneg ‖x‖)
    have hl := log_le_sub_one_of_pos (show 0<1+L*‖x‖^2 by positivity)
    have hmax : max (1-‖x‖^2) 0 ≤ 1 := max_le (by linarith [sq_nonneg ‖x‖]) zero_le_one
    have hl' : log (1+L*‖x‖^2)/L ≤ ‖x‖^2 := (div_le_iff₀ hpos).mpr (by linarith)
    have hxs := pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖≤3 by linarith) 2
    have hys := pow_le_pow_left₀ (by positivity : 0≤1+‖y‖) (show 1+‖y‖≤3 by linarith) 6
    exact (mul_le_mul (by linarith : profile L (‖x‖^2) ≤ 10) hys (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith [exp_pos 1]) (by positivity))
  · have hx₁ : 1 ≤ ‖x‖ := by linarith
    let s := ‖x‖^2
    have hs : 1≤s := by dsimp [s]; nlinarith only [hx₁,sq_nonneg (‖x‖-1)]
    have hsp := zero_lt_one.trans_le hs
    have hfac := pow_div_factorial_le_exp s hsp.le 4
    norm_num [Nat.factorial] at hfac
    have he' : s*exp (1-s)*s^3 ≤ 24*exp 1 := by
      rw [exp_sub]
      field_simp
      linarith only [hfac]
    have hys := pow_le_pow_left₀ (by positivity : 0≤1+‖y‖) (show 1+‖y‖ ≤ 3*‖x‖ by linarith) 6
    calc
      _ ≤ (s*exp (1-s))*(3*‖x‖)^6 := mul_le_mul (profile_gaussian_tail hL hs) hys (by positivity) (by positivity)
      _ = (s*exp (1-s)*s^3)*3^6 := by dsimp [s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)

theorem profile_integral_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {L δ : ι → ℝ} (p : ι → OSFourSpace → OSFourSpace) (hm : ∀ i, Measurable (p i))
    (hL : Tendsto L l atTop) (hδ : Tendsto δ l (𝓝 0)) (he : ∀ᶠ i in l, ∀ y, ‖p i y-y‖ ≤ δ i) :
    Tendsto (fun i => ∫ y, profile (L i) (‖p i y‖^2)) l (𝓝 (∫ y : OSFourSpace, max (1-‖y‖^2) 0)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => (24*exp 1+10)*3^6*normalPacketWeight y)
  · exact Eventually.of_forall (fun i => (by unfold profile; fun_prop : Measurable (fun y => profile (L i) (‖p i y‖^2))).aestronglyMeasurable)
  · filter_upwards [he,hL.eventually_ge_atTop 1,hδ.eventually_lt_const zero_lt_one] with i hi hL' hδ'
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (profile_nonneg (zero_lt_one.trans_le hL') (sq_nonneg _))).le.trans
      (profile_packet hL' _ _ ((hi y).trans hδ'.le))
  · exact normal_packet_weight_integrable.const_mul _
  · filter_upwards [(show ∀ᵐ y : OSFourSpace, y ≠ 0 from compl_mem_ae_iff.mpr (measure_singleton _))] with y hy
    have hp : Tendsto (fun i => p i y) l (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (he.mono fun _ hi => hi y) hδ
    exact profile_limit hL (hp.norm.pow 2) (sq_pos_of_pos (norm_pos_iff.mpr hy))

theorem profile_integral_value :
    (∫ y : OSFourSpace, max (1-‖y‖^2) 0) = π^2/6 := by
  rw [integral_fun_norm_addHaar (E := OSFourSpace) volume (fun r : ℝ => max (1-r^2) 0),
    fourDimensional_unitBall_volume]
  have h : (∫ r in Ioi (0:ℝ), r^3*max (1-r^2) 0) = ∫ r in (0:ℝ)..1, r^3-r^5 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ←integral_indicator measurableSet_Ioi,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hz : 0<r
      · rw [indicator_of_mem (show r ∈ Ioi 0 from hz)]
        by_cases hr : r≤1
        · rw [indicator_of_mem (show r ∈ Ioc 0 1 from ⟨hz,hr⟩),
            max_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤1+r by linarith)] : 0≤1-r^2)]
          ring
        · rw [indicator_of_notMem (show r ∉ Ioc 0 1 from fun h => hr h.2),
            max_eq_right (by nlinarith [sq_nonneg (r-1)] : 1-r^2≤0),mul_zero]
      · rw [indicator_of_notMem (show r ∉ Ioi 0 from hz),
          indicator_of_notMem (show r ∉ Ioc 0 1 from fun h => hz h.1)]
  have hI : (∫ r in (0:ℝ)..1,r^3-r^5) = 1/12 := by
    have h3 : IntervalIntegrable (fun r : ℝ => r^3) volume 0 1 := (by fun_prop : Continuous (fun r : ℝ => r^3)).intervalIntegrable ..
    have h5 : IntervalIntegrable (fun r : ℝ => r^5) volume 0 1 := (by fun_prop : Continuous (fun r : ℝ => r^5)).intervalIntegrable ..
    rw [intervalIntegral.integral_sub h3 h5,integral_pow,integral_pow]
    norm_num
  simp only [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul, Nat.reduceSub] at *
  rw [h,hI]
  norm_num
  ring

end UV.HeatLinkDeterminant
