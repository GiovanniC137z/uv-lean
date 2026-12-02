import UV.WardFiniteBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual finite-ball symmetric-difference estimate, with an
explicit routing-independent boundary constant. -/
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped BigOperators Topology ENNReal

namespace UV

def wardBallShell (Q : DiracMomentum) (R : ℝ) : Set DiracMomentum :=
  closedBall 0 (R + ‖Q‖) \ ball 0 (R - ‖Q‖)

theorem ward_ball_symmetric_difference_subset_shell (Q : DiracMomentum) (R : ℝ) :
    (ball (0 : DiracMomentum) R \ ball Q R) ∪ (ball Q R \ ball 0 R) ⊆ wardBallShell Q R := by
  intro k hk
  have hq := norm_nonneg Q
  have hsub := norm_sub_le k Q
  have hadd : ‖k‖ ≤ ‖k - Q‖ + ‖Q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (k - Q) Q
  rcases hk with ⟨hk0, hkQ⟩ | ⟨hkQ, hk0⟩
  · have h0 : ‖k‖ < R := by simpa only [mem_ball, dist_zero_right] using hk0
    have hQ : R ≤ ‖k - Q‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hkQ
    constructor
    · simp only [mem_closedBall, dist_zero_right]
      linarith
    · simp only [mem_ball, dist_zero_right, not_lt]
      linarith
  · have h0 : R ≤ ‖k‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hk0
    have hQ : ‖k - Q‖ < R := by simpa only [mem_ball, dist_eq_norm] using hkQ
    constructor
    · simp only [mem_closedBall, dist_zero_right]
      linarith
    · simp only [mem_ball, dist_zero_right, not_lt]
      linarith

theorem four_dimensional_ball_volume_real {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : DiracMomentum) r) = π ^ 2 / 2 * r ^ 4 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even
    (k := 2) (by simp [DiracMomentum])]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.factorial_succ,
    Nat.factorial_zero, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem four_dimensional_closedBall_volume_real {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : DiracMomentum) r) = π ^ 2 / 2 * r ^ 4 := by
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_even
    (k := 2) (by simp [DiracMomentum])]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.factorial_succ,
    Nat.factorial_zero, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem wardBallShell_volume_bound (Q : DiracMomentum) {R : ℝ} (hR : 4 * ‖Q‖ < R) :
    volume.real (wardBallShell Q R) ≤ 8 * π ^ 2 * ‖Q‖ * R ^ 3 := by
  have hq : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hR0 : 0 < R := by linarith
  have hmin : 0 ≤ R - ‖Q‖ := by linarith
  have hsub : ball (0 : DiracMomentum) (R - ‖Q‖) ⊆ closedBall 0 (R + ‖Q‖) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  rw [wardBallShell, measureReal_diff hsub measurableSet_ball
    (isCompact_closedBall (0 : DiracMomentum) (R + ‖Q‖)).measure_ne_top,
    four_dimensional_closedBall_volume_real (by positivity), four_dimensional_ball_volume_real hmin]
  have hs : ‖Q‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hq hR0.le).mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hR0.le hq)
  have hd : (R + ‖Q‖) ^ 4 - (R - ‖Q‖) ^ 4 ≤ 16 * R ^ 3 * ‖Q‖ := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ π ^ 2 / 2 by positivity)
  nlinarith

theorem wardLaplaceKernel_antitone_nonnegative (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    wardLaplaceKernel ρ a v ≤ wardLaplaceKernel ρ a u := by
  rw [wardLaplaceKernel_eq ρ a (hu.trans huv), wardLaplaceKernel_eq ρ a hu]
  exact nonnegative_laplace_antitone ρ hp (mul_nonneg (sq_nonneg _) hu)
    (mul_le_mul_of_nonneg_left huv (sq_nonneg _))

theorem bareWardCutoffTerm_shell_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a m : ℝ) (Q : DiracMomentum) (ν : Fin 4)
    {R : ℝ} (hR : 4 * ‖Q‖ < R) {k : DiracMomentum} (hk : k ∈ wardBallShell Q R) :
    ‖bareWardCutoffTerm (wardLaplaceKernel ρ a) m Q ν k‖ ≤
      (8 / R) * wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) ^ 2 := by
  have hq : 0 ≤ ‖Q‖ := norm_nonneg Q
  have hR0 : 0 < R := by linarith
  have hlow : 0 < R - 2 * ‖Q‖ := by linarith
  have hkR : R - ‖Q‖ ≤ ‖k‖ := by
    simpa only [mem_ball, dist_zero_right, not_lt] using hk.2
  have hk0 : 0 < ‖k‖ := by linarith
  have hsub : ‖k‖ ≤ ‖k - Q‖ + ‖Q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (k - Q) Q
  have hF0 (u : ℝ) := (wardLaplaceKernel_mass_bounds ρ hp a u).1
  have hF1 : wardLaplaceKernel ρ a (‖k‖ ^ 2) ≤ wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) :=
    wardLaplaceKernel_antitone_nonnegative ρ hp a (sq_nonneg _)
      ((sq_le_sq₀ hlow.le (norm_nonneg k)).mpr (by linarith))
  have hF2 : wardLaplaceKernel ρ a (‖k - Q‖ ^ 2) ≤ wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) :=
    wardLaplaceKernel_antitone_nonnegative ρ hp a (sq_nonneg _)
      ((sq_le_sq₀ hlow.le (norm_nonneg (k - Q))).mpr (by linarith))
  have hT : ‖Matrix.trace (bareWardLine m k ν)‖ ≤ 8 / R := by
    apply (bareWardLine_trace_norm_bound m k ν hk0).trans
    apply (div_le_div_iff₀ hk0 hR0).mpr
    linarith
  unfold bareWardCutoffTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hF0 _), abs_of_nonneg (hF0 _)]
  have hFF := mul_le_mul hF1 hF2 (hF0 _) (hF0 _)
  have hb := mul_le_mul hFF hT (norm_nonneg _) (mul_nonneg (hF0 _) (hF0 _))
  convert hb using 1
  ring

theorem norm_integral_ball_difference_le_shell
    (C : DiracMomentum → ℂ) (Q : DiracMomentum) (R : ℝ)
    (h0 : IntegrableOn C (ball 0 R)) (hQ : IntegrableOn C (ball Q R))
    {B : ℝ} (hB : 0 ≤ B) (hCB : ∀ k ∈ wardBallShell Q R, ‖C k‖ ≤ B) :
    ‖(∫ k in ball (0 : DiracMomentum) R, C k) - ∫ k in ball Q R, C k‖ ≤
      2 * B * volume.real (wardBallShell Q R) := by
  have hs := ward_ball_symmetric_difference_subset_shell Q R
  have hs0 : ball (0 : DiracMomentum) R \ ball Q R ⊆ wardBallShell Q R := fun k hk => hs (Or.inl hk)
  have hsQ : ball Q R \ ball (0 : DiracMomentum) R ⊆ wardBallShell Q R := fun k hk => hs (Or.inr hk)
  have hfin : volume (wardBallShell Q R) < ∞ :=
    lt_of_le_of_lt (measure_mono diff_subset) (isCompact_closedBall (0 : DiracMomentum) (R + ‖Q‖)).measure_lt_top
  have hleft := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt (measure_mono hs0) hfin) (fun k hk => hCB k (hs0 hk))
  have hright := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt (measure_mono hsQ) hfin) (fun k hk => hCB k (hsQ hk))
  have hleft' := hleft.trans (mul_le_mul_of_nonneg_left (measureReal_mono hs0 hfin.ne) hB)
  have hright' := hright.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsQ hfin.ne) hB)
  have he0 := integral_inter_add_diff (s := ball (0 : DiracMomentum) R) measurableSet_ball h0
    (t := ball Q R)
  have heQ := integral_inter_add_diff (s := ball Q R) measurableSet_ball hQ
    (t := ball (0 : DiracMomentum) R)
  rw [inter_comm (ball Q R)] at heQ
  have he : (∫ k in ball (0 : DiracMomentum) R, C k) - ∫ k in ball Q R, C k =
      (∫ k in ball (0 : DiracMomentum) R \ ball Q R, C k) -
        ∫ k in ball Q R \ ball (0 : DiracMomentum) R, C k := by
    rw [← he0, ← heQ]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The literal O_Q(R^2) shell bound, with explicit constant 128*pi^2*|Q|. -/
theorem ward_ball_boundary_error_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a m : ℝ) (Q : DiracMomentum) (ν : Fin 4)
    {R : ℝ} (hR : 4 * ‖Q‖ < R) :
    ‖bareWardBallError (wardLaplaceKernel ρ a) m Q ν R‖ ≤
      (128 * π ^ 2 * ‖Q‖) * R ^ 2 * wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) ^ 2 := by
  have hR0 : 0 < R := by nlinarith [norm_nonneg Q]
  have h0 := bareWardCutoffTerm_integrableOn_ball (wardLaplaceKernel_continuous ρ hp a).measurable
    (fun u => wardLaplaceKernel_mass_bounds ρ hp a u) m Q 0 ν R
  have hQ := bareWardCutoffTerm_integrableOn_ball (wardLaplaceKernel_continuous ρ hp a).measurable
    (fun u => wardLaplaceKernel_mass_bounds ρ hp a u) m Q Q ν R
  have h := norm_integral_ball_difference_le_shell
    (bareWardCutoffTerm (wardLaplaceKernel ρ a) m Q ν) Q R h0 hQ
    (B := (8 / R) * wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) ^ 2) (by positivity)
    (fun k hk => bareWardCutoffTerm_shell_bound ρ hp a m Q ν hR hk)
  apply h.trans
  have hv := mul_le_mul_of_nonneg_left (wardBallShell_volume_bound Q hR)
    (show 0 ≤ 2 * ((8 / R) * wardLaplaceKernel ρ a ((R - 2 * ‖Q‖) ^ 2) ^ 2) by positivity)
  convert hv using 1
  field_simp
  ring

end UV
