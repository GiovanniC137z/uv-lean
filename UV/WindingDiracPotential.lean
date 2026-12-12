import UV.WindingDiracVacuum
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Return to the independent-of-normal-coordinate position-space source.
The transferred momentum is the input minus the output, hence the
positive phase. Each free external transfer uses angular Fourier measure. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.ExtendNativeHolonomy
open scoped RealInnerProductSpace SchwartzMap ENNReal
namespace UV.ChargedWord

def reflectedScale : OSFourSpace ≃L[ℝ] OSFourSpace :=
  (LinearEquiv.smulOfNeZero ℝ OSFourSpace (-(2*π)⁻¹) (neg_ne_zero.mpr (by positivity))).toContinuousLinearEquiv

def profile (a : 𝓢(OSFourSpace, ℂ)) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ reflectedScale (SchwartzMap.fourierTransformCLM ℂ a)

theorem profile_value (a : 𝓢(OSFourSpace, ℂ)) (p : OSFourSpace) :
    profile a p = ∫ x, Complex.exp ((⟪x,p⟫ : ℂ) * Complex.I) * a x := by
  change Real.fourierIntegral a ((-(2*π)⁻¹) • p) = _
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  field_simp [pi_ne_zero]

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)

def directions (i : Fin n → Fin 4) : Axes n :=
  fun j => ⟨EuclideanSpace.single (i j) 1, by simp⟩

open Classical in
/-- Every coordinate assignment, placement, contact and nonzero winding
is included at once. Here n+1 is the order in the external four-potential.
The theorem holds for complex Schwartz profiles, hence for real fields. -/
theorem potential_absolute (A : Profiles 4) (n d : ℕ) (θ : ℝ) :
    (∑ i : Fin (n+1) → Fin 4, ∑ r ∈ Finset.range (n+2), ∑ v : Fin r → Block (n+1),
      if multilinear v then ∫⁻ y, ‖marked C (directions i) v (momentumExteriorTransfers (n := n))
        (normalization C r / (((2*π)^(4*n) : ℝ) : ℂ))
        (fun x => fields (fun j => profile (A (i j))) (momentumExteriorTransfers x)) θ d y‖ₑ
          ∂law r volume else 0) < ⊤ :=
  ENNReal.sum_lt_top.mpr (fun i _ => all_orders C (directions i)
    (fun r => normalization C r / (((2*π)^(4*n) : ℝ) : ℂ))
    (fun j => profile (A (i j))) θ d)

end UV.ChargedWord
