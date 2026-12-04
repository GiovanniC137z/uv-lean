import UV.GaussianZeroEvaluation
import UV.GeneralRadialGaussian
import UV.Subordination
import UV.RevisionCurvatureDeterminant

/-! The fixed-plane bridge bubble and the first-passage representation of the
Poisson multiplier on a four-torus of period 2π. -/

noncomputable section
open MeasureTheory Set Real

namespace UV

/-- Equation eq:uv-joint-bridge-bubble. Here σ is the variance parameter of the
relative displacement, so the two heat factors of the bubble each have depth σ/2. -/
theorem jointBridgeBubble_exact {σ m : ℝ} (hσ : 0 < σ) (hm : 0 < m) :
    (2 * π) ^ (-4 : ℤ) * (∫ q : ScalarMomentum,
      exp (-σ * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) ^ 2) =
      ((1 + m ^ 2 * σ) * exp (m ^ 2 * σ) * exponentialIntegral (m ^ 2 * σ) - 1) /
        (16 * π ^ 2) := by
  have h := gaussianBubbleEuclidean_zero_closed (half_pos hσ) hm
  rw [gaussianBubbleEuclidean, show 2 * (σ / 2) * m ^ 2 = m ^ 2 * σ by ring] at h
  convert h using 2
  apply integral_congr_ae
  filter_upwards with q
  simp only [add_zero, div_mul_div_comm, ← Real.exp_add]
  rw [show -(σ / 2) * ‖q‖ ^ 2 + -(σ / 2) * ‖q‖ ^ 2 = -σ * ‖q‖ ^ 2 by ring,
    pow_two (‖q‖ ^ 2 + m ^ 2)]

/-- The physical bridge has σ = DTv(1-v). The two marks are distinct on a
positive-duration return, which gives absolute convergence of its momentum integral. -/
theorem jointBridgeBubble_at_separation {D T v m : ℝ} (hD : 0 < D) (hT : 0 < T)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    let σ := D * T * v * (1 - v)
    let b := m ^ 2 * σ
    let f := fun q : ScalarMomentum => exp (-σ * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2) ^ 2
    Integrable f ∧ (2 * π) ^ (-4 : ℤ) * (∫ q, f q) =
      ((1 + b) * exp b * exponentialIntegral b - 1) / (16 * π ^ 2) := by
  dsimp only
  have hσ := mul_pos (mul_pos (mul_pos hD hT) hv.1) (sub_pos.mpr hv.2)
  refine ⟨?_, jointBridgeBubble_exact hσ hm⟩
  have hg := general_radial_gaussian_integrable (n := 4) (by decide)
    (d := 0) le_rfl hσ
  simp only [Real.rpow_zero, one_mul] at hg
  apply (hg.div_const ((m ^ 2) ^ 2)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (exp_nonneg _) (by positivity)
    (pow_le_pow_left₀ (sq_nonneg m) (le_add_of_nonneg_left (sq_nonneg ‖q‖)) 2)

/-- The literal positive-half-line density multiplied by the heat multiplier. -/
def normalFirstPassageIntegrand (ℓ r t : ℝ) : ℝ :=
  ℓ * exp (-ℓ ^ 2 / (4 * t)) / (2 * √π * t ^ ((3 : ℝ) / 2)) * exp (-t * r ^ 2)

/-- Scaling the first-passage time by ℓ² reduces the integral to the normalized
stable-half kernel, including zero tangential frequency. -/
theorem normalFirstPassage_integral {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) :
    (∫ t : ℝ in Ioi 0, normalFirstPassageIntegrand ℓ r t) = exp (-(ℓ * r)) := by
  have hscale := integral_comp_mul_left_Ioi (normalFirstPassageIntegrand ℓ r) 0
    (sq_pos_of_pos hℓ)
  simp only [mul_zero, smul_eq_mul] at hscale
  have hpow : (ℓ ^ 2) ^ ((3 : ℝ) / 2) = ℓ ^ 3 := by
    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le]
    norm_num
  have hpoint : (∫ x : ℝ in Ioi 0, normalFirstPassageIntegrand ℓ r (ℓ ^ 2 * x)) =
      ∫ x : ℝ in Ioi 0, ((ℓ ^ 2)⁻¹ / (2 * √π)) * oqedDensityCore (ℓ * r) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have hxpow : x ^ (-(3 : ℝ) / 2) = (x ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hx'.le]
    dsimp only [normalFirstPassageIntegrand, oqedDensityCore]
    rw [Real.mul_rpow (sq_nonneg ℓ) hx'.le, hpow, hxpow]
    have he : -ℓ ^ 2 / (4 * (ℓ ^ 2 * x)) + -(ℓ ^ 2 * x) * r ^ 2 =
        -((ℓ * r) ^ 2 * x) - 1 / (4 * x) := by field_simp; ring
    rw [← he, Real.exp_add]
    field_simp
  rw [hpoint, integral_const_mul, oqedDensityCore_integral (mul_nonneg hℓ.le hr)] at hscale
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp at hscale
  linarith

/-- Equation eq:uvpeC-phase on the actual integer lattice, with the Euclidean
frequency used by the fixed-plane torus. The positive integral also converges absolutely. -/
theorem torusPhase_firstPassage (k : Fin 4 → ℤ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let r := RevisionCurvatureDeterminant.latticeFrequency k
    IntegrableOn (normalFirstPassageIntegrand ℓ r) (Ioi 0) ∧
      exp (-ℓ * r) = ∫ t : ℝ in Ioi 0, normalFirstPassageIntegrand ℓ r t := by
  dsimp only
  have h := normalFirstPassage_integral hℓ
    (r := RevisionCurvatureDeterminant.latticeFrequency k) (Real.sqrt_nonneg _)
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (Real.exp_pos _).ne'),
    by simpa only [neg_mul] using h.symm⟩

end UV
