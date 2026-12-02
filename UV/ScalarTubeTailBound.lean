import UV.ScalarRadialTail

/-! The exact, uniform complex-bubble tail estimate obtained by integrating
its original pointwise envelope outside the retained Euclidean ball. -/
noncomputable section
open MeasureTheory Set Real

namespace UV

theorem fourier_exp_norm_tail {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (2 * Real.pi) ^ (-4 : ℤ) *
      (∫ k : ScalarMomentum in {k | R < ‖k‖}, Real.exp (-2 * a * ‖k‖)) =
      Real.exp (-2 * a * R) / (8 * Real.pi ^ 2) *
        radialExponentialTailPolynomial (2 * a) R := by
  have hmeas : MeasurableSet {k : ScalarMomentum | R < ‖k‖} :=
    isOpen_lt continuous_const continuous_norm |>.measurableSet
  have hh := fourier_radial_integral ((Ioi R).indicator (fun r => Real.exp (-2 * a * r)))
  have he : (fun k : ScalarMomentum =>
      (Ioi R).indicator (fun r => Real.exp (-2 * a * r)) ‖k‖) =
      {k : ScalarMomentum | R < ‖k‖}.indicator (fun k => Real.exp (-2 * a * ‖k‖)) := by
    funext k
    simp only [indicator, mem_Ioi, mem_setOf_eq]
  have hr : (fun r : ℝ => r ^ 3 *
      (Ioi R).indicator (fun t => Real.exp (-2 * a * t)) r) =
      (Ioi R).indicator (fun r => r ^ 3 * Real.exp (-2 * a * r)) := by
    funext r
    by_cases hx : r ∈ Ioi R <;> simp [hx]
  rw [he, integral_indicator hmeas, hr, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hR)] at hh
  rw [hh]
  have hx := radial_exponential_cubic_tail (by positivity : 0 < 2 * a) hR
  simp only [neg_mul]
  rw [hx]
  ring

theorem scalarTubeEnvelope_fourier_tail {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (M m d : ℝ) :
    (2 * Real.pi) ^ (-4 : ℤ) *
      (∫ k : ScalarMomentum in {k | R < ‖k‖}, scalarTubeEnvelope a M m d k) =
      Real.exp (2 * a * M - 2 * a * R) /
        (8 * Real.pi ^ 2 * (m ^ 2 - d ^ 2 / 4) ^ 2) *
          radialExponentialTailPolynomial (2 * a) R := by
  have he : scalarTubeEnvelope a M m d = fun k =>
      (Real.exp (2 * a * M) / (m ^ 2 - d ^ 2 / 4) ^ 2) * Real.exp (-2 * a * ‖k‖) := by
    funext k
    unfold scalarTubeEnvelope
    ring
  rw [he, integral_const_mul]
  calc
    _ = (Real.exp (2 * a * M) / (m ^ 2 - d ^ 2 / 4) ^ 2) *
        ((2 * Real.pi) ^ (-4 : ℤ) *
          ∫ k : ScalarMomentum in {k | R < ‖k‖}, Real.exp (-2 * a * ‖k‖)) := by ring
    _ = _ := by
      rw [fourier_exp_norm_tail ha hR,
        show 2*a*M - 2*a*R = 2*a*M + (-2*a*R) by ring, Real.exp_add]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

def scalarTubeTruncation (a M m R : ℝ) (P : TubeMomentum) : ℂ :=
  (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ) *
    ∫ k : ScalarMomentum in {k | ‖k‖ ≤ R}, scalarTubeIntegrand a M m P k

/-- Literal equation `eq:OQED-bubble-radial-tail`, including its original
routing, complex domain, normalization, and the retained closed ball. -/
theorem scalarTubeBubble_radial_tail {a M m d R : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hM : 0 < M) (hd : 0 ≤ d)
    (hdlt : d < 2 * min m M) (hR : 0 ≤ R)
    {P : TubeMomentum} (hP : ‖tubeImag P‖ ≤ d) :
    ‖scalarTubeBubble a M m P - scalarTubeTruncation a M m R P‖ ≤
      Real.exp (2 * a * M - 2 * a * R) /
        (8 * Real.pi ^ 2 * (m ^ 2 - d ^ 2 / 4) ^ 2) *
          radialExponentialTailPolynomial (2 * a) R := by
  have hi := scalarTubeIntegrand_integrable ha hm hM (lt_of_le_of_lt hP hdlt)
  have hmeas : MeasurableSet {k : ScalarMomentum | ‖k‖ ≤ R} :=
    isClosed_le continuous_norm continuous_const |>.measurableSet
  have hsplit := integral_add_compl hmeas hi
  have hc : {k : ScalarMomentum | ‖k‖ ≤ R}ᶜ = {k | R < ‖k‖} := by
    ext k
    simp
  rw [hc] at hsplit
  have he : scalarTubeBubble a M m P - scalarTubeTruncation a M m R P =
      (((2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ) *
        ∫ k : ScalarMomentum in {k | R < ‖k‖}, scalarTubeIntegrand a M m P k := by
    unfold scalarTubeBubble scalarTubeTruncation
    rw [← hsplit]
    ring
  rw [he, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-4 : ℤ))]
  calc
    _ ≤ (2 * Real.pi) ^ (-4 : ℤ) *
        ∫ k : ScalarMomentum in {k | R < ‖k‖}, ‖scalarTubeIntegrand a M m P k‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi) ^ (-4 : ℤ) *
        ∫ k : ScalarMomentum in {k | R < ‖k‖}, scalarTubeEnvelope a M m d k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono hi.norm.integrableOn
        (scalarTubeEnvelope_integrable ha M m d).integrableOn
        (scalarTubeIntegrand_norm_bound ha hm hM hd hdlt hP)
    _ = _ := scalarTubeEnvelope_fourier_tail ha hR M m d

end UV
