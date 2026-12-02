import UV.WardRadialExhaustion

/-! The actual four-dimensional Ward-bubble exhaustion with its R^4
coefficient and a quantitatively proved O(R^3) remainder. -/
noncomputable section
open MeasureTheory Filter Set Real Asymptotics
open scoped Topology Interval

namespace UV

def wardTraceBall (a M m e R : ℝ) : ℝ :=
  (2 * Real.pi)^(-4 : ℤ) *
    ∫ k : DiracMomentum in Metric.ball 0 R, wardTrace a M m e (‖k‖^2)

theorem wardTraceBall_radial (a M m e : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    wardTraceBall a M m e R = (8 * Real.pi^2)⁻¹ *
      ∫ r in (0 : ℝ)..R, r^3 * wardTrace a M m e (r^2) := by
  have h := fourier_radial_integral ((Iio R).indicator (fun r : ℝ => wardTrace a M m e (r^2)))
  have hl : (fun q : DiracMomentum =>
      (Iio R).indicator (fun r : ℝ => wardTrace a M m e (r^2)) ‖q‖) =
      (Metric.ball 0 R).indicator (fun q : DiracMomentum => wardTrace a M m e (‖q‖^2)) := by
    funext q
    simp only [indicator, mem_Iio, Metric.mem_ball, dist_zero_right]
  rw [hl, integral_indicator measurableSet_ball] at h
  have hr : (fun r : ℝ => r^3 *
      (Iio R).indicator (fun r : ℝ => wardTrace a M m e (r^2)) r) =
      (Iio R).indicator (fun r : ℝ => r^3 * wardTrace a M m e (r^2)) := by
    funext r
    by_cases hh : r < R <;> simp [indicator, hh]
  rw [hr, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR] at h
  exact h

theorem wardTraceBall_exact_remainder {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (M m e : ℝ) :
    wardTraceBall a M m e R + e^2*a^2/(8*Real.pi^2)*R^4 =
      (8*Real.pi^2)⁻¹ * ∫ r in (0 : ℝ)..R, wardRadialError a M m e r := by
  rw [wardTraceBall_radial a M m e hR]
  have he : (fun r : ℝ => r^3 * wardTrace a M m e (r^2)) =
      fun r => wardRadialError a M m e r - (4*e^2*a^2) * r^3 := by
    funext r
    unfold wardRadialError
    ring
  have hp : IntervalIntegrable (fun r : ℝ => (4*e^2*a^2)*r^3) volume 0 R :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 0 R
  rw [he, intervalIntegral.integral_sub (wardRadialError_intervalIntegrable ha hR M m e) hp,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, sub_zero]
  ring

theorem wardTraceBall_remainder_bound {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (M m e : ℝ) :
    |wardTraceBall a M m e R + e^2*a^2/(8*Real.pi^2)*R^4| ≤
      e^2/(8*Real.pi^2)*((16+4*a^2*M^2)*R^2/2 + 8*a*R^3/3) := by
  rw [wardTraceBall_exact_remainder ha hR M m e, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (8*Real.pi^2)⁻¹)]
  calc
    _ ≤ (8*Real.pi^2)⁻¹ * (e^2*((16+4*a^2*M^2)*R^2/2+8*a*R^3/3)) :=
      mul_le_mul_of_nonneg_left (wardRadialError_integral_bound ha hR M m e) (by positivity)
    _ = _ := by ring

/-- Includes M=0: the local endpoint was handled before taking R large. -/
theorem wardTraceBall_remainder_isBigO {a : ℝ} (ha : 0 ≤ a) (M m e : ℝ) :
    (fun R : ℝ => wardTraceBall a M m e R + e^2*a^2/(8*Real.pi^2)*R^4)
      =O[atTop] (fun R : ℝ => R^3) := by
  apply IsBigO.of_bound (e^2/(8*Real.pi^2)*((16+4*a^2*M^2)/2+8*a/3))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : 0 ≤ R := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hR0 3)]
  apply (wardTraceBall_remainder_bound ha hR0 M m e).trans
  have hp : R^2 ≤ R^3 := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hR)]
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (16+4*a^2*M^2)/2 by positivity)
  have hc : 0 ≤ e^2/(8*Real.pi^2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

/-- The coefficient comes from the actual matrix bubble of every
continuous Ward-compatible vertex, not a standalone scalar ansatz. -/
theorem dressedWardBubbleTrace_ball_exhaustion
    (G : DiracMomentum → DiracMomentum → Fin 4 → DiracMatrix)
    {a : ℝ} (ha : 0 ≤ a) (M e : ℝ) {m : ℝ} (hm : 0 < m)
    (hw : DressedWardCompatible a M m G)
    (hc : ∀ k : DiracMomentum, k ≠ 0 → ∀ μ,
      ContinuousAt (fun p : DiracMomentum × DiracMomentum => G p.1 p.2 μ) (k, k)) :
    (fun R : ℝ => (2*Real.pi)^(-4 : ℤ) *
      (∫ k : DiracMomentum in Metric.ball 0 R, (dressedWardBubbleTrace G a M m e k).re) +
        e^2*a^2/(8*Real.pi^2)*R^4) =O[atTop] (fun R : ℝ => R^3) := by
  have he (R : ℝ) : (∫ k : DiracMomentum in Metric.ball 0 R,
      (dressedWardBubbleTrace G a M m e k).re) =
      ∫ k : DiracMomentum in Metric.ball 0 R, wardTrace a M m e (‖k‖^2) := by
    apply integral_congr_ae
    have hn : ∀ᵐ k : DiracMomentum, k ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hn] with k hk
    rw [dressedWardBubbleTrace_eq G a M e hm hw k hk (hc k hk), Complex.ofReal_re]
  simp_rw [he]
  exact wardTraceBall_remainder_isBigO ha M m e

end UV
