import UV.WardLocalIntegrability

/-! The exact finite-ball Ward identity, with its actual translated
ball and no use of separately convergent full-space split terms. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped BigOperators Topology

namespace UV

theorem ward_ball_translation_preimage (Q : DiracMomentum) (R : ℝ) :
    (fun k : DiracMomentum => k + Q) ⁻¹' ball Q R = ball 0 R := by
  ext k
  simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]

theorem ward_ball_translation_integral (C : DiracMomentum → ℂ)
    (Q : DiracMomentum) (R : ℝ) :
    (∫ k in ball (0 : DiracMomentum) R, C (k + Q)) = ∫ k in ball Q R, C k := by
  have h := (measurePreserving_add_right (volume : Measure DiracMomentum) Q).setIntegral_preimage_emb
    (Homeomorph.addRight Q).measurableEmbedding C (ball Q R)
  rwa [ward_ball_translation_preimage] at h

theorem ward_ball_subset_centered_closedBall (Q : DiracMomentum) (R : ℝ) :
    ball Q R ⊆ closedBall (0 : DiracMomentum) (R + ‖Q‖) := by
  intro k hk
  have hkR : ‖k - Q‖ < R := by simpa only [mem_ball, dist_eq_norm] using hk
  have hn : ‖k‖ ≤ ‖k - Q‖ + ‖Q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (k - Q) Q
  simp only [mem_closedBall, dist_zero_right]
  linarith

theorem bareWardCutoffTerm_integrableOn_ball
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q P : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    IntegrableOn (bareWardCutoffTerm F m Q ν) (ball P R) :=
  (bareWardCutoffTerm_integrableOn_closedBall hF hFM m Q ν (R + ‖P‖)).mono_set
    (ward_ball_subset_centered_closedBall P R)

theorem bareWardCutoffTerm_shift_integrableOn_ball
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    IntegrableOn (fun k => bareWardCutoffTerm F m Q ν (k + Q)) (ball 0 R) := by
  have h := (measurePreserving_add_right (volume : Measure DiracMomentum) Q).integrableOn_comp_preimage
    (Homeomorph.addRight Q).measurableEmbedding
    (f := bareWardCutoffTerm F m Q ν) (s := ball Q R)
  rw [ward_ball_translation_preimage] at h
  exact h.mpr (bareWardCutoffTerm_integrableOn_ball hF hFM m Q Q ν R)

def bareWardBallError (F : ℝ → ℝ) (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) : ℂ :=
  (∫ k in ball (0 : DiracMomentum) R, bareWardCutoffTerm F m Q ν k) -
    ∫ k in ball Q R, bareWardCutoffTerm F m Q ν k

/-- The exact source finite-domain identity is valid even for the
canonical massless expressions, because all local singularities are integrable. -/
theorem bare_ward_finite_ball_identity
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    IntegrableOn (bareWardContracted F m Q ν) (ball 0 R) ∧
    (∫ k in ball (0 : DiracMomentum) R, bareWardContracted F m Q ν k) =
      (∫ k in ball (0 : DiracMomentum) R, bareWardRemainder F m Q ν k) +
        bareWardBallError F m Q ν R := by
  have hC := bareWardCutoffTerm_integrableOn_ball hF hFM m Q 0 ν R
  have hCs := bareWardCutoffTerm_shift_integrableOn_ball hF hFM m Q ν R
  have hJ := (bareWardRemainder_integrableOn_closedBall hF hFM m Q ν R).mono_set
    ball_subset_closedBall
  have hpoint : (fun k => bareWardRemainder F m Q ν k + bareWardCutoffTerm F m Q ν k -
      bareWardCutoffTerm F m Q ν (k + Q)) =ᵐ[volume.restrict (ball 0 R)]
      bareWardContracted F m Q ν :=
    Eventually.of_forall fun k => (bare_ward_pointwise_common_domain F m Q ν k).symm
  refine ⟨((hJ.add hC).sub hCs).congr hpoint, ?_⟩
  rw [← integral_congr_ae hpoint]
  have hs := integral_sub (hJ.add hC) hCs
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add hJ hC, ward_ball_translation_integral]
  unfold bareWardBallError
  ring

/-- The exact Fourier-normalized finite-ball formula, with arbitrary
fixed normalization lambda (in particular (2*pi)^(-4)). -/
theorem bare_ward_finite_ball_normalized
    {F : ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hFM : ∀ u, 0 ≤ F u ∧ F u ≤ M)
    (m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) (Λ : ℂ) :
    (∫ k in ball (0 : DiracMomentum) R, Λ * bareWardContracted F m Q ν k) =
      (∫ k in ball (0 : DiracMomentum) R, Λ * bareWardRemainder F m Q ν k) +
      ((∫ k in ball (0 : DiracMomentum) R, Λ * bareWardCutoffTerm F m Q ν k) -
        ∫ k in ball Q R, Λ * bareWardCutoffTerm F m Q ν k) := by
  simp only [integral_const_mul]
  rw [(bare_ward_finite_ball_identity hF hFM m Q ν R).2]
  unfold bareWardBallError
  ring

theorem wardLaplace_finite_ball_identity (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a m : ℝ) (Q : DiracMomentum) (ν : Fin 4) (R : ℝ) :
    (∫ k in ball (0 : DiracMomentum) R, bareWardContracted (wardLaplaceKernel ρ a) m Q ν k) =
      (∫ k in ball (0 : DiracMomentum) R, bareWardRemainder (wardLaplaceKernel ρ a) m Q ν k) +
        bareWardBallError (wardLaplaceKernel ρ a) m Q ν R :=
  (bare_ward_finite_ball_identity (wardLaplaceKernel_continuous ρ hp a).measurable
    (fun u => wardLaplaceKernel_mass_bounds ρ hp a u) m Q ν R).2

end UV
