import UV.WardBallBoundaryBound
import UV.QEDTail

/-! Vanishing of the actual finite-ball Ward boundary error from the
original tensor integrability hypothesis, including zero fermion mass. -/
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology ENNReal

namespace UV

theorem integrable_Ioi_tail_tendsto_zero {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun u : ℝ => ∫ v in Ioi u, f v) atTop (𝓝 0) := by
  have he : (⋂ u : ℝ, Ioi u) = ∅ := by
    ext v
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false]
    intro h
    exact lt_irrefl v (h v)
  have ht := tendsto_setIntegral_of_antitone
    (μ := volume) (f := f) (s := fun u : ℝ => Ioi u)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h) ⟨0, hi⟩
  simpa only [he, setIntegral_empty] using ht

/-- An integrable nonnegative decreasing profile has u*f(u) tending to
zero. This is proved with its actual half-interval integral. -/
theorem nonnegative_antitone_integrable_mul_tendsto_zero
    {f : ℝ → ℝ} (hn : ∀ u ∈ Ioi 0, 0 ≤ f u)
    (hm : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun u : ℝ => u * f u) atTop (𝓝 0) := by
  have hb {u : ℝ} (hu : 0 < u) :
      u * f u ≤ 2 * ∫ v in Ioi (u / 2), f v := by
    have hh : 0 < u / 2 := half_pos hu
    have hs : Ioc (u / 2) u ⊆ Ioi 0 := fun v hv => hh.trans hv.1
    have hconst := setIntegral_ge_of_const_le (μ := volume)
      (f := f) (c := f u) measurableSet_Ioc (by simp)
      (fun v hv => hm (hh.trans hv.1) hu hv.2) (hi.mono_set hs)
    rw [volume_real_Ioc_of_le (by linarith : u / 2 ≤ u)] at hconst
    have htail := setIntegral_mono_set (μ := volume)
      (s := Ioc (u / 2) u) (t := Ioi (u / 2))
      (hi.mono_set (Ioi_subset_Ioi hh.le))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv; exact hn v (hh.trans hv))
      (Eventually.of_forall fun v hv => hv.1)
    linarith
  apply squeeze_zero' (g := fun u : ℝ => 2 * ∫ v in Ioi (u / 2), f v)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mul_nonneg hu.le (hn u hu)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact hb hu
  have ht := (integrable_Ioi_tail_tendsto_zero hi).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa only [mul_zero] using ht.const_mul 2

theorem wardLaplaceKernel_square_mul_tendsto_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    Tendsto (fun u : ℝ => u * wardLaplaceKernel ρ a u ^ 2) atTop (𝓝 0) := by
  apply nonnegative_antitone_integrable_mul_tendsto_zero
    (fun u _ => sq_nonneg _) _ hi
  intro u hu v _ huv
  exact pow_le_pow_left₀ (wardLaplaceKernel_mass_bounds ρ hp a v).1
    (wardLaplaceKernel_antitone_nonnegative ρ hp a hu.le huv) 2

theorem wardLaplaceKernel_shifted_square_decay
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) (q : ℝ) :
    Tendsto (fun R : ℝ => R ^ 2 * wardLaplaceKernel ρ a ((R - 2 * q) ^ 2) ^ 2)
      atTop (𝓝 0) := by
  have hs : Tendsto (fun R : ℝ => R - 2 * q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have ht := (wardLaplaceKernel_square_mul_tendsto_zero ρ hp a hi).comp
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hs)
  apply squeeze_zero' (g := fun R : ℝ =>
    4 * ((R - 2 * q) ^ 2 * wardLaplaceKernel ρ a ((R - 2 * q) ^ 2) ^ 2))
  · exact Eventually.of_forall fun R => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (4 * |q|)] with R hR
    have hq := abs_nonneg q
    have hqa := le_abs_self q
    have hqb := neg_abs_le q
    have hb : R ^ 2 ≤ 4 * (R - 2 * q) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hb
      (sq_nonneg (wardLaplaceKernel ρ a ((R - 2 * q) ^ 2)))
    nlinarith
  simpa only [mul_zero] using ht.const_mul 4

/-- The limit in eq:Ward-boundary-error, under precisely the original
tensor L1 hypothesis, and for all nonnegative fermion masses. -/
theorem ward_ball_boundary_error_tendsto_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ)
    {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum) (ν : Fin 4)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) :
    Tendsto (bareWardBallError (wardLaplaceKernel ρ a) m Q ν) atTop (𝓝 0) := by
  have hi := wardLaplaceKernel_square_integrable_of_tensor ρ hp a hm Q hH
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun R : ℝ =>
    (128 * π ^ 2 * ‖Q‖) * R ^ 2 * wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) ^ 2)
  · exact Eventually.of_forall fun R => norm_nonneg _
  · filter_upwards [eventually_gt_atTop (4 * ‖Q‖)] with R hR
    exact ward_ball_boundary_error_bound ρ hp a m Q ν hR
  have ht := (wardLaplaceKernel_shifted_square_decay ρ hp a hi ‖Q‖).const_mul
    (128 * π ^ 2 * ‖Q‖)
  simpa only [mul_zero, mul_assoc] using ht

theorem ward_ball_normalized_boundary_error_tendsto_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ)
    {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum) (ν : Fin 4) (Λ : ℂ)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) :
    Tendsto (fun R =>
      (∫ k in ball (0 : DiracMomentum) R, Λ * bareWardCutoffTerm (wardLaplaceKernel ρ a) m Q ν k) -
      ∫ k in ball Q R, Λ * bareWardCutoffTerm (wardLaplaceKernel ρ a) m Q ν k)
      atTop (𝓝 0) := by
  have ht := (ward_ball_boundary_error_tendsto_zero ρ hp a hm Q ν hH).const_mul Λ
  simpa only [bareWardBallError, integral_const_mul, mul_sub, mul_zero] using ht

end UV
