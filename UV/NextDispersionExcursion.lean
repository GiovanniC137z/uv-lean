import UV.LateFinishExcursion
import UV.NextDispersionCost

/-! Excursion scalar responses, their Maxwell inversion and odd-character
rate matching. The measured band is prescribed externally. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV.DispersionNodes

/-- The real part of the exponential transform on positive times. -/
theorem excursion_laplace_cos {E : ℝ} (he : 0 < E) (ω : ℝ) :
    IntegrableOn (fun t => exp (-E*t)*cos (ω*t)) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), exp (-E*t)*cos (ω*t)) = E/(ω^2+E^2) := by
  let z := -(E:ℂ) + ω * Complex.I
  have hz : z.re < 0 := by simpa [z] using he
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have heq : (fun t : ℝ => exp (-E*t)*cos (ω*t)) =
      fun t : ℝ => (Complex.exp (z*t)).re := by
    ext t
    simp [Complex.exp_re,z]
  rw [heq]
  refine ⟨hi.re, ?_⟩
  have h : (∫ t : ℝ in Ioi 0, (Complex.exp (z*t)).re) =
      (∫ t : ℝ in Ioi 0, Complex.exp (z*t)).re := integral_re hi
  rw [h,integral_exp_mul_complex_Ioi hz]
  simp [z,Complex.div_re,Complex.normSq_apply,pow_two]
  ring

/-- Exact exponential waiting-time factor for a uniform spatial direction. -/
theorem rectangular_excursion {E : ℝ} (he : 0 < E) (ω ℓ : ℝ) :
    2*ℓ^2/3 * (∫ t in Ioi (0:ℝ), E * exp (-E*t) * (1-cos (ω*t))) =
      2*ℓ^2/3 * (ω^2/(ω^2+E^2)) := by
  obtain ⟨hi,h⟩ := excursion_laplace_cos he ω
  have ht := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0
  simp only [mul_assoc E, integral_const_mul]
  simp only [mul_sub,mul_one]
  rw [integral_sub ht hi, integral_exp_mul_Ioi (neg_lt_zero.mpr he),h,mul_zero,exp_zero]
  field_simp
  ring

/-- Differentiate the unit Maxwell inverse in the coupling-squared
parameter at zero. The specified signed Hessian uses the actual gamma
and chord integral before reducing it to a massive-pole response. -/
theorem excursion_maxwell_variation {s X : ℝ} (hs : 0 < s) (hx : 0 < X)
    (rate k e : ℝ) :
    let K := 2*√(s/4)/√π * (UV.LateFinish.raised (3/2) s 0 - UV.LateFinish.raised (3/2) s X)
    let c := -4*rate*k/s
    HasDerivAt (fun u : ℝ => (X - u*(rate*e^2*k*K))⁻¹)
      (e^2*c/s * ((X+s)⁻¹ - X⁻¹)) 0 := by
  intro K c
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (rate*e^2*k*K)).const_sub X).inv
    (by simpa using hx.ne')
  convert h using 1
  unfold K c
  rw [UV.LateFinish.excursion_response hs hx.le]
  simp only [zero_mul,sub_zero]
  field_simp
  ring

end UV.DispersionNodes
