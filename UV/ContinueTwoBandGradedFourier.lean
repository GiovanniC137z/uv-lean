import UV.ContinueTwoBandGradedWilson
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Angular-frequency Fourier inversion for a general matrix-valued
Schwartz hopping symbol, with the manuscript's positive plane-wave phase.
Every spatial derivative is the Fourier transform of a polarized
displacement moment of the inverse kernel. -/

noncomputable section
open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform SchwartzMap

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def gradedFourierScale : Spatial ≃L[ℝ] Spatial :=
  (LinearEquiv.smulOfUnit (M := Spatial) (Units.mk0 (-2*Real.pi) (by positivity))).toContinuousLinearEquiv

/-- The factor of `2π` converts the cycle-frequency Fourier transform of
Mathlib to the angular-frequency positive Fourier convention of the
sector slice. -/
def gradedDisplacementKernel (f : 𝓢(Spatial,E)) : 𝓢(Spatial,E) :=
  (SchwartzMap.fourierTransformCLE ℂ).symm (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ gradedFourierScale f)

theorem graded_displacement_inversion (f : 𝓢(Spatial,E)) (k : Spatial) :
    (∫ z, twoBandDisplacementWave k z • gradedDisplacementKernel f z) = f k := by
  let y := gradedFourierScale.symm k
  have hy : (-(2:ℝ)*Real.pi) • y = k := gradedFourierScale.apply_symm_apply k
  have h := congrArg (fun F : 𝓢(Spatial,E) => F y)
    ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ gradedFourierScale f))
  change 𝓕 (gradedDisplacementKernel f) y = f (gradedFourierScale y) at h
  rw [Real.fourierIntegral_eq',gradedFourierScale.apply_symm_apply] at h
  convert h using 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change _ = exp (↑(-2*Real.pi*⟪z,y⟫) * I) • _
  rw [←real_inner_smul_right,hy]
  rfl

private def gradedAngularPairing : Spatial →L[ℝ] Spatial →L[ℝ] ℝ := (-(2*Real.pi)⁻¹) • innerSL ℝ

private theorem graded_angular_transform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (h : Spatial → F) (k : Spatial) :
    VectorFourier.fourierIntegral Real.fourierChar volume gradedAngularPairing.toLinearMap₁₂ h k =
    ∫ z, twoBandDisplacementWave k z • h z := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change exp (↑(-2*Real.pi*((-(2*Real.pi)⁻¹)*⟪z,k⟫))*I) • h z = _
  rw [show -2*Real.pi*((-(2*Real.pi)⁻¹)*⟪z,k⟫) = ⟪z,k⟫ by field_simp]
  rfl

theorem graded_displacement_moments (f : 𝓢(Spatial,E)) {n : ℕ} (u : Fin n → UnitVector Spatial) (k : Spatial) :
    (∫ z, (twoBandDisplacementWave k z*(∏ j, I*(⟪z,(u j).val⟫:ℂ))) • gradedDisplacementKernel f z) =
      iteratedFDeriv ℝ n f k (fun j => (u j).val) := by
  let L := gradedAngularPairing
  let K := gradedDisplacementKernel f
  have hT : VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ K = f := funext fun x =>
    (graded_angular_transform K x).trans (graded_displacement_inversion f x)
  have hD := VectorFourier.iteratedFDeriv_fourierIntegral (N := (n:ℕ∞)) L
    (fun j _ => K.integrable_pow_mul volume j) K.continuous.aestronglyMeasurable (le_refl (n:ℕ∞))
  have hv := congrArg (fun F : Spatial → ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) E =>
    F k (fun j => (u j).val)) hD
  rw [hT] at hv
  rw [show iteratedFDeriv ℝ n f k (fun j => (u j).val)=_ from hv]
  change _ = VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂
    (fun z => VectorFourier.fourierPowSMulRight L K z n) k (fun j => (u j).val)
  rw [Real.fourierIntegral_continuousMultilinearMap_apply' (VectorFourier.integrable_fourierPowSMulRight L
    (K.integrable_pow_mul volume n) K.continuous.aestronglyMeasurable),graded_angular_transform]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [VectorFourier.fourierPowSMulRight_apply]
  change _ = twoBandDisplacementWave k z • ((-(2*(Real.pi:ℂ)*I))^n • (∏ j, (-(2*Real.pi)⁻¹)*⟪z,(u j).val⟫) • K z)
  rw [←Complex.coe_smul (E := E),smul_smul,smul_smul]
  congr 1
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_prod]
  have hπ : -(2*(Real.pi:ℂ)*I)*((-(2*Real.pi)⁻¹:ℝ):ℂ)=I := by push_cast; field_simp
  have he := congrArg (· ^ n) hπ
  dsimp only at he
  rw [mul_pow] at he
  linear_combination -twoBandDisplacementWave k z * (∏ j, (⟪z,(u j).val⟫:ℂ)) * he

end UV.SectorPlane
