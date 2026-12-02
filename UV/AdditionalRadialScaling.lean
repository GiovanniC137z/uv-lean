import UV.RadialEndpointExpansion
import UV.EffectiveRadialEndpoints

/-! Exact dimensionless rescaling of the defining radial integral. -/

noncomputable section
open MeasureTheory Set

namespace UV

theorem radialEndpointIntegral_eq_effectiveRadialJ (u a : ℝ) :
    radialEndpointIntegral u a = effectiveRadialJ u a := by
  unfold radialEndpointIntegral effectiveRadialJ
  congr 1
  funext r
  congr 2
  ring

/-- The positive half-line dilation, with the actual Jacobian a⁻¹ and
the radial weight a⁻³, proves the source's dimensionless identity. -/
theorem radialEndpointIntegral_scaling {a : ℝ} (ha : 0 < a) (u : ℝ) :
    radialEndpointIntegral u a = a⁻¹ ^ 4 * radialEndpointIntegral (u / a ^ 2) 1 := by
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => x ^ 3 * Real.exp (-x - (u / a ^ 2) * x ^ 2)) 0 ha
  simp only [mul_zero, smul_eq_mul] at h
  have he : (fun r : ℝ => (a * r) ^ 3 *
      Real.exp (-(a * r) - (u / a ^ 2) * (a * r) ^ 2)) =
      (fun r : ℝ => a ^ 3 * (r ^ 3 * Real.exp (-(a * r) - u * r ^ 2))) := by
    funext r
    have hx : (u / a ^ 2) * (a * r) ^ 2 = u * r ^ 2 := by
      field_simp
    rw [hx, mul_pow]
    ring
  rw [he, integral_const_mul] at h
  have h' : a ^ 3 * radialEndpointIntegral u a =
      a⁻¹ * radialEndpointIntegral (u / a ^ 2) 1 := by
    simpa only [radialEndpointIntegral, one_mul] using h
  apply (mul_left_cancel₀ (pow_ne_zero 3 ha.ne'))
  rw [h']
  field_simp

theorem effectiveRadialJ_scaling {a : ℝ} (ha : 0 < a) (u : ℝ) :
    effectiveRadialJ u a = a⁻¹ ^ 4 * effectiveRadialJ (u / a ^ 2) 1 := by
  simpa only [radialEndpointIntegral_eq_effectiveRadialJ] using
    radialEndpointIntegral_scaling ha u

end UV
