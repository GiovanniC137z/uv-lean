import UV.HeatLinkChargedMarks
import UV.ContinueWilsonFourierHeat
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The normalized four-dimensional heat endpoint and the plus-sign
Fourier transform on the universal cover of the locked plane. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane
open scoped ContDiff RealInnerProductSpace FourierTransform Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

def density (σ : ℝ) (z : OSFourSpace) :=
  ((4*π*σ^2)^2)⁻¹ * wilsonHeatWindow (4*σ^2)⁻¹ z

theorem density_eq (σ : ℝ) (z : OSFourSpace) :
    density σ z = exp (-‖z‖^2/(4*σ^2)) / (4*π*σ^2)^2 := by
  unfold density wilsonHeatWindow
  rw [show -((4*σ^2)⁻¹)*‖z‖^2 = -‖z‖^2/(4*σ^2) by ring]
  ring

theorem density_pos {σ : ℝ} (hσ : 0<σ) (z : OSFourSpace) : 0<density σ z := by
  rw [density_eq]; positivity

theorem density_moment {σ : ℝ} (hσ : 0<σ) (n : ℕ) :
    Integrable (fun z : OSFourSpace => ‖z‖^n*density σ z) := by
  let c := ((4*π*σ^2)^2)⁻¹
  let a := (4*σ^2)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have h := (integrable_real_degree_gaussian (μ := (volume : Measure OSFourSpace)) (D := (n:ℝ))
    ha (by positivity)).const_mul c
  simp only [rpow_natCast] at h
  apply h.mono' (by unfold density wilsonHeatWindow; fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (density_pos hσ _).le)]
  change ‖z‖^n*(c*exp (-a*‖z‖^2)) ≤ c*((1+‖z‖^n)*exp (-(a*‖z‖^2)))
  rw [neg_mul]; nlinarith [mul_nonneg hc (exp_pos (-(a*‖z‖^2))).le]

def phase (k z : OSFourSpace) := Complex.exp ((⟪z,k⟫ : ℝ)*Complex.I)

theorem phase_norm (k z : OSFourSpace) : ‖phase k z‖=1 := by simp [phase,Complex.norm_exp]

theorem density_transform {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    (∫ z, phase k z * (density σ z:ℂ)) = (exp (-(σ^2*‖k‖^2)):ℂ) := by
  let a := (4*σ^2)⁻¹
  let c := ((4*π*σ^2)^2)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  have hf (z : OSFourSpace) : phase k z*(density σ z:ℂ) = (c:ℂ)*((wilsonHeatWindow a z:ℂ)*thinPlaneWave z k) := by
    simp only [phase,density,Complex.ofReal_mul,thinPlaneWave,c,a,mul_comm Complex.I]; ring
  simp_rw [hf]
  rw [integral_const_mul,wilson_heat_fourier ha]
  rw [←Complex.ofReal_mul,Complex.ofReal_inj]
  unfold wilsonHeatKernel wilsonHeatWindow
  have he : (4*a)⁻¹=σ^2 := by dsimp [a]; field_simp
  rw [he,neg_mul,←mul_assoc]
  have hn : c*(π/a)^2=1 := by dsimp [a,c]; field_simp
  rw [hn,one_mul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def plusTransform (f : OSFourSpace → F) (k : OSFourSpace) := ∫ z, phase k z • f z

private def angularPairing : OSFourSpace →L[ℝ] OSFourSpace →L[ℝ] ℝ := (-(2*π)⁻¹) • innerSL ℝ

private theorem angular_apply (z k : OSFourSpace) : angularPairing z k = -(2*π)⁻¹*⟪z,k⟫ := rfl

private theorem as_fourier (f : OSFourSpace → F) (k : OSFourSpace) :
    VectorFourier.fourierIntegral Real.fourierChar volume angularPairing.toLinearMap₁₂ f k = plusTransform f k := by
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul,plusTransform]
  congr 1
  funext z
  change Complex.exp (↑(-2*π*angularPairing z k)*Complex.I) • f z = _
  rw [angular_apply,show -2*π*(-(2*π)⁻¹*⟪z,k⟫)=⟪z,k⟫ by field_simp]
  rfl

/-- The same sign is used for the Fourier phase and every labelled
Wilson insertion. The target can be the full spin matrix space. -/
theorem plus_marked_transform (f : OSFourSpace → F) (hf : AEStronglyMeasurable f)
    (hm : ∀ n : ℕ, Integrable (fun z => ‖z‖^n*‖f z‖)) {n : ℕ}
    (u : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) :
    iteratedFDeriv ℝ n (plusTransform f) k (fun j => (u j).val) =
    ∫ z, phase k z • ((∏ j, Complex.I*(⟪z,(u j).val⟫:ℝ)) • f z) := by
  have hD := VectorFourier.iteratedFDeriv_fourierIntegral (N := (n:ℕ∞)) angularPairing (fun r _ => hm r) hf (le_refl (n:ℕ∞))
  have hv := congrArg (fun G : OSFourSpace → ContinuousMultilinearMap ℝ (fun _ : Fin n => OSFourSpace) F =>
    G k (fun j => (u j).val)) hD
  rw [show plusTransform f = _ from (funext (as_fourier f)).symm]
  apply hv.trans
  dsimp only
  rw [Real.fourierIntegral_continuousMultilinearMap_apply'
    (VectorFourier.integrable_fourierPowSMulRight angularPairing (hm n) hf),as_fourier,plusTransform]
  congr 1
  funext z
  rw [VectorFourier.fourierPowSMulRight_apply]
  simp_rw [angular_apply]
  rw [←Complex.coe_smul,smul_smul,Complex.ofReal_prod]
  simp only [Complex.ofReal_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : -(2*(π:ℂ)*Complex.I)*((-(2*π)⁻¹:ℝ):ℂ) = Complex.I := by push_cast; field_simp
  have hp := congrArg (fun x : ℂ => x^n) he
  change (_*_)^n = _ at hp
  rw [mul_pow] at hp
  simp only [smul_smul]
  congr 1
  calc
    _ = phase k z * (((-(2*(π:ℂ)*Complex.I))^n*((-(2*π)⁻¹:ℝ):ℂ)^n) * ∏ j, (⟪z,(u j).val⟫:ℂ)) := by ring
    _ = _ := by rw [hp]

end UV.HeatLinkMarks
