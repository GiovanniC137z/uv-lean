import UV.ExpandedRadialOperatorComplex

/-! The complexification is the same displayed real Green kernel acting
on complex-valued L² data, and its actual range has Dirichlet traces. -/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace UV.ExpandedRadialOperator

theorem complex_kernel_integrable {c : ℝ} (hc : 0 < c)
    (f : ComplexRadialL2) (r : ℝ) :
    Integrable (fun s => (collarGreenKernel c r s : ℂ) * f s) radialMeasure := by
  apply (L2.integrable_inner (𝕜 := ℂ) (complexEmbed (greenRow hc r)) f).congr
  filter_upwards [complexEmbed_coe (greenRow hc r), greenRow_coe hc r] with s hs ht
  simp [hs, ht, mul_comm]

theorem complex_kernel_re {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) (r : ℝ) :
    (∫ s, (collarGreenKernel c r s : ℂ) * f s ∂radialMeasure).re =
      greenResponse c (realPart f) r := by
  change RCLike.re (∫ s, (collarGreenKernel c r s : ℂ) * f s ∂radialMeasure) = _
  rw [← integral_re (complex_kernel_integrable hc f r)]
  apply integral_congr_ae
  filter_upwards [realPart_coe f] with s hs
  simp [hs]

theorem complex_kernel_im {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) (r : ℝ) :
    (∫ s, (collarGreenKernel c r s : ℂ) * f s ∂radialMeasure).im =
      greenResponse c (imagPart f) r := by
  change RCLike.im (∫ s, (collarGreenKernel c r s : ℂ) * f s ∂radialMeasure) = _
  rw [← integral_im (complex_kernel_integrable hc f r)]
  apply integral_congr_ae
  filter_upwards [imagPart_coe f] with s hs
  simp [hs]

theorem complexGreen_coe {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    ∀ᵐ r ∂radialMeasure, complexGreen hc f r =
      ∫ s, (collarGreenKernel c r s : ℂ) * f s ∂radialMeasure := by
  have hr := realPart_coe (complexGreen hc f)
  have hi := imagPart_coe (complexGreen hc f)
  rw [realPart_complexGreen] at hr
  rw [imagPart_complexGreen] at hi
  filter_upwards [hr, hi, greenOperator_coe hc (realPart f),
    greenOperator_coe hc (imagPart f)] with r hR hI hr hi
  apply Complex.ext
  · exact hR.symm.trans (hr.trans (complex_kernel_re hc f r).symm)
  · exact hI.symm.trans (hi.trans (complex_kernel_im hc f r).symm)

theorem complexRadialOperator_domain_trace {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) :
    ∃ v : ℝ → ℂ, Continuous v ∧ v 0 = 0 ∧ v 1 = 0 ∧
      ∀ᵐ r ∂radialMeasure, (u : ComplexRadialL2) r = v r := by
  let f := complexRadialOperator hc u
  let v : ℝ → ℂ := fun r => (greenResponse c (realPart f) r : ℂ) +
    Complex.I * (greenResponse c (imagPart f) r : ℂ)
  have hC : Continuous v :=
    (Complex.continuous_ofReal.comp (greenResponse_continuous hc _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (greenResponse_continuous hc _)))
  have h0 : v 0 = 0 := by simp [v, (greenResponse_dirichlet c _).1]
  have h1 : v 1 = 0 := by simp [v, (greenResponse_dirichlet c _).2]
  refine ⟨v, hC, h0, h1, ?_⟩
  have h := complexGreen_coe hc f
  rw [show complexGreen hc f = u from complexGreen_radialOperator hc u] at h
  filter_upwards [h] with r hr
  rw [hr]
  apply Complex.ext
  · simpa [v] using complex_kernel_re hc f r
  · simpa [v] using complex_kernel_im hc f r

theorem complexGreen_complexEmbed {c : ℝ} (hc : 0 < c) (f : RealRadialL2) :
    complexGreen hc (complexEmbed f) = complexEmbed (greenOperator hc f) := by
  simp [complexGreen_apply]

/-- Complex tests are parametrized by their arbitrary real and imaginary
smooth components; both are required to have support inside `(0,1)`. -/
theorem complex_test_inverse {c : ℝ} (hc : 0 < c) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    complexGreen hc
      (complexEmbed (regularRadial (dirichletExpression c u) (testExpression_continuous c u hu hsu)) +
        Complex.I • complexEmbed (regularRadial (dirichletExpression c v) (testExpression_continuous c v hv hsv))) =
      complexEmbed (regularRadial u hu.continuous) +
        Complex.I • complexEmbed (regularRadial v hv.continuous) := by
  rw [map_add, map_smul, complexGreen_complexEmbed, complexGreen_complexEmbed,
    green_inverse_on_test hc u hu hsu, green_inverse_on_test hc v hv hsv]

theorem complex_test_mem {c : ℝ} (hc : 0 < c) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    complexEmbed (regularRadial u hu.continuous) +
      Complex.I • complexEmbed (regularRadial v hv.continuous) ∈
        (complexRadialOperator hc).domain :=
  ⟨_, complex_test_inverse hc u v hu hv hsu hsv⟩

theorem complexRadialOperator_on_test {c : ℝ} (hc : 0 < c) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    complexRadialOperator hc
      ⟨complexEmbed (regularRadial u hu.continuous) +
          Complex.I • complexEmbed (regularRadial v hv.continuous),
        complex_test_mem hc u v hu hv hsu hsv⟩ =
      complexEmbed (regularRadial (dirichletExpression c u) (testExpression_continuous c u hu hsu)) +
        Complex.I • complexEmbed (regularRadial (dirichletExpression c v) (testExpression_continuous c v hv hsv)) := by
  apply complexGreen_injective hc
  rw [complexGreen_radialOperator]
  exact (complex_test_inverse hc u v hu hv hsu hsv).symm

theorem complexRadialOperator_test_energy {c : ℝ} (hc : 0 < c) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : tsupport u ⊆ Ioo 0 1) (hsv : tsupport v ⊆ Ioo 0 1) :
    (⟪complexRadialOperator hc
      ⟨complexEmbed (regularRadial u hu.continuous) +
          Complex.I • complexEmbed (regularRadial v hv.continuous),
        complex_test_mem hc u v hu hv hsu hsv⟩,
      complexEmbed (regularRadial u hu.continuous) +
        Complex.I • complexEmbed (regularRadial v hv.continuous)⟫_ℂ).re =
      radialEnergy c u + radialEnergy c v := by
  have hU := radialOperator_test_energy hc u hu hsu
  have hV := radialOperator_test_energy hc v hv hsv
  rw [radialOperator_on_test hc u hu hsu] at hU
  rw [radialOperator_on_test hc v hv hsv] at hV
  rw [complexRadialOperator_on_test hc u v hu hv hsu hsv]
  simp [complex_inner_decomposition, hU, hV]

end UV.ExpandedRadialOperator
