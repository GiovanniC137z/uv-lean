import UV.Response
import UV.PoleFamily

/-! Exact two-response Neumann constants and finite-rate refinements.
The inverses and pole remainder in these statements are the actual ones
constructed in the previously verified modules. -/

noncomputable section
open Set Metric Complex
open scoped Topology Matrix.Norms.L2Operator

namespace UV

variable {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]

/-- The original response margin uses `‖D X‖`, without replacing it by
the generally larger product `‖D‖ ‖X‖`. -/
theorem response_original_inverse_bound {D X : R} (hD : IsUnit D)
    (hX : ‖D * X‖ < 1) :
    IsUnit (Ring.inverse D - X) ∧
      ‖Ring.inverse (Ring.inverse D - X)‖ ≤ ‖D‖ / (1 - ‖D * X‖) := by
  obtain ⟨hU, hUbound⟩ := response_inverse_one_sub_bound (le_refl ‖D * X‖) hX
  have hfac : Ring.inverse D * (1 - D * X) = Ring.inverse D - X := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel D hD, one_mul]
  have hA : IsUnit (Ring.inverse D - X) := hfac ▸ hD.ringInverse.mul hU
  have hi : Ring.inverse (Ring.inverse D - X) = Ring.inverse (1 - D * X) * D := by
    simpa only [mul_one] using
      (show Ring.inverse (Ring.inverse D - X) * 1 =
        Ring.inverse (1 - D * X) * D from by
        apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hA).mpr
        rw [← hfac, mul_assoc, ← mul_assoc (1 - D * X),
          Ring.mul_inverse_cancel _ hU, one_mul, Ring.inverse_mul_cancel D hD])
  refine ⟨hA, ?_⟩
  rw [hi]
  calc
    _ ≤ ‖Ring.inverse (1 - D * X)‖ * ‖D‖ := norm_mul_le _ _
    _ ≤ (1 / (1 - ‖D * X‖)) * ‖D‖ :=
      mul_le_mul_of_nonneg_right hUbound (norm_nonneg _)
    _ = _ := by ring

/-- The literal ordered identity for two responses. -/
theorem response_original_resolvent_identity {D X Y : R} (hD : IsUnit D)
    (hX : ‖D * X‖ < 1) (hY : ‖D * Y‖ < 1) :
    Ring.inverse (Ring.inverse D - X) - Ring.inverse (Ring.inverse D - Y) =
      Ring.inverse (Ring.inverse D - X) * (X - Y) *
        Ring.inverse (Ring.inverse D - Y) := by
  rw [response_resolvent_identity (response_original_inverse_bound hD hX).1
    (response_original_inverse_bound hD hY).1]
  congr 2
  abel

/-- Separate `r_X` and `r_Y` in the source resolvent error denominator. -/
theorem response_original_resolvent_bound {D X Y : R} (hD : IsUnit D)
    (hX : ‖D * X‖ < 1) (hY : ‖D * Y‖ < 1) :
    ‖Ring.inverse (Ring.inverse D - X) - Ring.inverse (Ring.inverse D - Y)‖ ≤
      ‖D‖ ^ 2 / ((1 - ‖D * X‖) * (1 - ‖D * Y‖)) * ‖X - Y‖ := by
  have hx := (response_original_inverse_bound hD hX).2
  have hy := (response_original_inverse_bound hD hY).2
  have hx0 : 0 < 1 - ‖D * X‖ := sub_pos.mpr hX
  rw [response_original_resolvent_identity hD hX hY]
  calc
    _ ≤ (‖Ring.inverse (Ring.inverse D - X)‖ * ‖X - Y‖) *
        ‖Ring.inverse (Ring.inverse D - Y)‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖D‖ / (1 - ‖D * X‖) * ‖X - Y‖) *
        (‖D‖ / (1 - ‖D * Y‖)) := by gcongr
    _ = _ := by field_simp

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The exact source Schur error formula and constant, with the channel
directions retained in the types of `U` and `V`. -/
theorem response_original_schur_error {D X Y : H →L[ℂ] H} (hD : IsUnit D)
    (hX : ‖D * X‖ < 1) (hY : ‖D * Y‖ < 1)
    (U : H →L[ℂ] K) (V : K →L[ℂ] H) :
    let RX := Ring.inverse (Ring.inverse D - X)
    let RY := Ring.inverse (Ring.inverse D - Y)
    (-U.comp ((RX - D).comp V) - -U.comp ((RY - D).comp V) =
      -U.comp ((RX * (X - Y) * RY).comp V)) ∧
    ‖-U.comp ((RX - D).comp V) - -U.comp ((RY - D).comp V)‖ ≤
      ‖U‖ * ‖V‖ * ‖D‖ ^ 2 /
        ((1 - ‖D * X‖) * (1 - ‖D * Y‖)) * ‖X - Y‖ := by
  dsimp only
  rw [response_schur_difference]
  constructor
  · rw [response_original_resolvent_identity hD hX hY]
  · rw [norm_neg]
    calc
      _ ≤ ‖U‖ * (‖Ring.inverse (Ring.inverse D - X) -
          Ring.inverse (Ring.inverse D - Y)‖ * ‖V‖) :=
        (U.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖U‖ * ((‖D‖ ^ 2 / ((1 - ‖D * X‖) * (1 - ‖D * Y‖)) *
          ‖X - Y‖) * ‖V‖) := by
        gcongr
        exact response_original_resolvent_bound hD hX hY
      _ = _ := by ring

/-- The error budget at an uncertain numerical centre follows from an
actual enclosed root and the separately certified approximate-root error. -/
theorem finite_pole_uncertain_center {zX zY c baseline : ℂ} {r ε : ℝ}
    (hX : ‖zX - c‖ < r) (hY : ‖zY - c‖ ≤ ε) :
    ‖zX - zY‖ < r + ε ∧
      |poleShiftRate (zX - baseline) - poleShiftRate (zY - baseline)| <
        2 * r + 2 * ε := by
  have hdist : ‖zX - zY‖ < r + ε := by
    calc
      _ ≤ ‖zX - c‖ + ‖c - zY‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r + ε := by rw [norm_sub_rev c zY]; exact add_lt_add_of_lt_of_le hX hY
  refine ⟨hdist, ?_⟩
  have hrate := finite_pole_rate_enclosure (baseline := baseline) hdist
  linarith

/-- Combining the actual holomorphic branch remainder with a certified
first-derivative error gives the displayed finite-versus-first-order rate. -/
theorem pole_combined_finite_rate_error {z : ℂ → ℂ} {θ R Λ E : ℝ} {rateY : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hz : DifferentiableOn ℂ z (ball 0 θ⁻¹))
    (hbound : ∀ l ∈ ball (0 : ℂ) θ⁻¹, ‖z l - z 0‖ ≤ R)
    (hfirst : |poleShiftRate (deriv z 0) - rateY| ≤ 2 * Λ * E) :
    |poleShiftRate (z 1 - z 0) - rateY| ≤
      2 * Λ * E + 2 * R * θ ^ 2 / (1 - θ) := by
  have hr := pole_branch_rate_remainder hθ hθ1 hz hbound
  calc
    _ ≤ |poleShiftRate (z 1 - z 0) - poleShiftRate (deriv z 0)| +
        |poleShiftRate (deriv z 0) - rateY| := abs_sub_le _ _ _
    _ ≤ 2 * R * θ ^ 2 / (1 - θ) + 2 * Λ * E := add_le_add hr hfirst
    _ = _ := by ring

end UV
