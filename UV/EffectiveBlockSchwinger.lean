import UV.RadialErrorFunction
import UV.DepthAsymptotics

/-! Actual radial/Schwinger reconstruction of the declared effective block.
Joint integrability is derived from positive mass and a>0 before Fubini. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace UV

def effectiveBlockJoint (a Δ : ℝ) (r u : ℝ) : ℝ :=
  r ^ 3 * Real.exp (-(a * r)) * (u * Real.exp (-(r ^ 2 + Δ) * u))

theorem effectiveBlockJoint_inner_integrable (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (r : ℝ) :
    IntegrableOn (effectiveBlockJoint a Δ r) (Ioi 0) := by
  have hi := radial_exponential_nat_moment_integrable
    (by nlinarith [sq_nonneg r] : 0 < r ^ 2 + Δ) 1
  have hi' : IntegrableOn (fun u : ℝ => u * Real.exp (-(r ^ 2 + Δ) * u))
      (Ioi 0) := by
    simpa only [pow_one, neg_mul] using hi
  exact hi'.const_mul (r ^ 3 * Real.exp (-(a * r)))

theorem effectiveBlockJoint_inner_integral (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (r : ℝ) :
    (∫ u : ℝ in Ioi 0, effectiveBlockJoint a Δ r u) =
      r ^ 3 * Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2 := by
  unfold effectiveBlockJoint
  rw [integral_const_mul]
  have h := radial_exponential_nat_moment
    (by nlinarith [sq_nonneg r] : 0 < r ^ 2 + Δ) 1
  norm_num only [pow_one, Nat.factorial_one, Nat.cast_one, Nat.reduceAdd, neg_mul] at h
  simp only [neg_mul]
  rw [h]
  ring

theorem effectiveBlockRadial_integrable {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    IntegrableOn (fun r : ℝ => r ^ 3 * Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2) (Ioi 0) := by
  apply ((radial_exponential_nat_moment_integrable ha 3).div_const (Δ ^ 2)).mono'
  · exact (by fun_prop : Measurable (fun r : ℝ =>
      r ^ 3 * Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg r]

theorem effectiveBlockJoint_integrable {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    Integrable (fun p : ℝ × ℝ => effectiveBlockJoint a Δ p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => effectiveBlockJoint a Δ p.1 p.2) := by
    unfold effectiveBlockJoint
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (effectiveBlockJoint_inner_integrable a hΔ)
  · apply (effectiveBlockRadial_integrable ha hΔ).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hn : (∫ u : ℝ in Ioi 0, ‖effectiveBlockJoint a Δ r u‖) =
        ∫ u : ℝ in Ioi 0, effectiveBlockJoint a Δ r u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hr' : 0 < r := hr
      have hu' : 0 < u := hu
      rw [Real.norm_of_nonneg (by unfold effectiveBlockJoint; positivity)]
    rw [hn, effectiveBlockJoint_inner_integral a hΔ]

theorem effectiveBlockJoint_outer_integral (a Δ u : ℝ) :
    (∫ r : ℝ in Ioi 0, effectiveBlockJoint a Δ r u) =
      u * Real.exp (-u * Δ) * radialEndpointIntegral u a := by
  have he : (fun r : ℝ => effectiveBlockJoint a Δ r u) =
      (fun r : ℝ => (u * Real.exp (-u * Δ)) *
        (r ^ 3 * Real.exp (-(a * r) - u * r ^ 2))) := by
    funext r
    unfold effectiveBlockJoint
    rw [show -(r ^ 2 + Δ) * u = -u * Δ + -(u * r ^ 2) by ring,
      Real.exp_add, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  rw [he, integral_const_mul]
  rfl

theorem effectiveBlockRadial_schwinger {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    (∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2) =
      ∫ u : ℝ in Ioi 0, u * Real.exp (-u * Δ) * radialEndpointIntegral u a := by
  simp_rw [← effectiveBlockJoint_inner_integral a hΔ]
  rw [integral_integral_swap (effectiveBlockJoint_integrable ha hΔ)]
  simp_rw [effectiveBlockJoint_outer_integral]

theorem effectiveBlock_spatial_schwinger {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) :
    (2 * Real.pi) ^ (-4 : ℤ) *
      (∫ q : ScalarMomentum, Real.exp (-(a * ‖q‖)) / (‖q‖ ^ 2 + Δ) ^ 2) =
      (8 * Real.pi ^ 2)⁻¹ *
        ∫ u : ℝ in Ioi 0, u * Real.exp (-u * Δ) * radialEndpointIntegral u a := by
  rw [fourier_radial_integral (fun r : ℝ => Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2)]
  have he : (fun r : ℝ => r ^ 3 * (Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2)) =
      (fun r : ℝ => r ^ 3 * Real.exp (-(a * r)) / (r ^ 2 + Δ) ^ 2) := by
    funext r
    ring
  rw [he, effectiveBlockRadial_schwinger ha hΔ]

def effectiveBlockEuclidean (a m : ℝ) (P : ScalarMomentum) : ℝ :=
  ∫ x : ℝ in (0 : ℝ)..1, (2 * Real.pi) ^ (-4 : ℤ) *
    ∫ q : ScalarMomentum, Real.exp (-(a * ‖q‖)) /
      (‖q‖ ^ 2 + (m ^ 2 + x * (1 - x) * ‖P‖ ^ 2)) ^ 2

/-- Exact eq:effective-J for the declared single-block model. -/
theorem effectiveBlockEuclidean_J {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (P : ScalarMomentum) :
    effectiveBlockEuclidean a m P = (8 * Real.pi ^ 2)⁻¹ *
      ∫ x : ℝ in (0 : ℝ)..1, ∫ u : ℝ in Ioi 0,
        u * Real.exp (-u * (m ^ 2 + x * (1 - x) * ‖P‖ ^ 2)) *
          radialEndpointIntegral u a := by
  unfold effectiveBlockEuclidean
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa using hx
  apply effectiveBlock_spatial_schwinger ha
  have hxnonneg : 0 ≤ x * (1 - x) * ‖P‖ ^ 2 :=
    mul_nonneg (mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2)) (sq_nonneg _)
  nlinarith [sq_pos_of_pos hm]

end UV
