import UV.WickBoundaryProbe
import UV.ContinueWilsonFourierHeat
import UV.GaussianSymbol

noncomputable section
namespace UV.CarrierTilt
open MeasureTheory Set Real Filter
open scoped SchwartzMap FourierTransform ComplexConjugate InnerProductSpace Topology
/-! The normalized isotropic heat probe on the full centered four-plane.
The local massive test cancels the covariance multiplier exactly.
Joint reflection preserves the inner product, and reflection of the
translated isotropic probe just reflects its center. -/

def density (τ : ℝ) (x : OSFourSpace) : ℝ :=
  ((4*Real.pi*τ)^2)⁻¹ * UV.wilsonHeatWindow (4*τ)⁻¹ x

private def dilation {s : ℝ} (hs : 0<s) : OSFourSpace ≃L[ℝ] OSFourSpace :=
  (LinearEquiv.smulOfUnit (M:=OSFourSpace) (Units.mk0 s hs.ne')).toContinuousLinearEquiv

private def originProbe {τ : ℝ} (hτ : 0<τ) : OSProbe :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Function.HasTemperateGrowth.const (E:=OSFourSpace) (((4*Real.pi*τ)^2)⁻¹ : ℂ))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (dilation (show 0<Real.sqrt (4*τ)⁻¹ by positivity)) UV.GaussianSymbol.gaussian)

private theorem originProbe_apply {τ : ℝ} (hτ : 0<τ) (z : OSFourSpace) :
    originProbe hτ z = (density τ z : ℂ) := by
  change Real.exp (-‖Real.sqrt (4*τ)⁻¹ • z‖^2) • (((4*Real.pi*τ)^2)⁻¹ : ℂ) = _
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
  simp [density,wilsonHeatWindow,Complex.real_smul,neg_mul,mul_comm]

private theorem shift_growth (x : OSFourSpace) :
    Function.HasTemperateGrowth (fun z : OSFourSpace => z + -x) := by
  apply Function.HasTemperateGrowth.of_fderiv _ (by fun_prop) (k:=1) (C:=1+‖x‖)
  · intro z
    rw [pow_one]
    have h := norm_add_le z (-x)
    rw [norm_neg] at h
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg z)]
  · have he : fderiv ℝ (fun z : OSFourSpace => z + -x) =
        fun _ => ContinuousLinearMap.id ℝ OSFourSpace := by
      funext z
      exact ((hasFDerivAt_id z).add_const (-x)).fderiv
    rw [he]
    exact Function.HasTemperateGrowth.const _

private def translatedProbe {τ : ℝ} (hτ : 0<τ) (x : OSFourSpace) : OSProbe :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (shift_growth x)
    (isometry_add_right (-x)).antilipschitz (originProbe hτ)

private theorem translatedProbe_apply {τ : ℝ} (hτ : 0<τ) (x z : OSFourSpace) :
    translatedProbe hτ x z = (density τ (x-z) : ℂ) := by
  change originProbe hτ (z-x) = _
  rw [originProbe_apply]
  simp only [density,wilsonHeatWindow,norm_sub_rev z x]

def heatVector {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (x : OSFourSpace) : OSMassiveFormSpace :=
  osBoundaryProbeVector hm (translatedProbe hτ x)

theorem heatVector_smearing {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (x : OSFourSpace) :
    ∃ f : OSProbe, (∀ z, f z = (density τ (x-z) : ℂ)) ∧
      heatVector hm hτ x = osBoundaryProbeVector hm f :=
  ⟨translatedProbe hτ x, translatedProbe_apply hτ x, rfl⟩

private theorem ordinary_inner {m : ℝ} (hm : 0<m) (p q : OSProbe) :
    inner ℝ (osBoundaryProbeVector hm p) (osBoundaryProbeVector hm q) =
      (∫ k, conj (𝓕 p k) * (osCovWeight m 0 k : ℂ) * 𝓕 q k).re := by
  simpa only [osReflectProbe_twice,osReflectedBlock,osReflectProbe_fourier,
    osTimeReflect_involutive _] using osBoundaryProbeVector_reflected hm (osReflectProbe p) q

theorem heatVector_pair {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (u : OSPositiveTimeTest) (x : OSFourSpace) :
    inner ℝ (osBoundaryProbeVector hm (osMassiveLocal m u.probe)) (heatVector hm hτ x) =
      ∫ z, u.value z * density τ (x-z) := by
  rw [heatVector,ordinary_inner]
  have he : (∫ k, conj (𝓕 (osMassiveLocal m u.probe) k) * (osCovWeight m 0 k : ℂ) *
      𝓕 (translatedProbe hτ x) k) = ∫ z, u.probe z * translatedProbe hτ x z := by
    rw [←osFourier_duality u.probe (translatedProbe hτ x).integrable]
    apply integral_congr_ae
    filter_upwards with k
    rw [osMassiveLocal_fourier,map_mul,Complex.conj_ofReal]
    have hf : ⇑u.probe = fun z => (u.value z : ℂ) := rfl
    rw [hf,osFourier_inverse_real]
    have hsym : (osMassiveSymbol m k : ℂ) ≠ 0 := by exact_mod_cast (osMassiveSymbol_pos hm k).ne'
    simp [osCovWeight,osTransferSymbol_zero]
    field_simp
    simp
  rw [he]
  have he' (z : OSFourSpace) : u.probe z * translatedProbe hτ x z =
      ((u.value z * density τ (x-z) : ℝ) : ℂ) := by
    rw [translatedProbe_apply,Complex.ofReal_mul]
    rfl
  simp_rw [he']
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem heatVector_reflected {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (u : OSPositiveTimeTest)
    (x : OSFourSpace) :
    inner ℝ (osBoundaryProbeVector hm (osReflectProbe (osMassiveLocal m u.probe)))
      (heatVector hm hτ x) = ∫ z, u.value z * density τ (osTimeReflect x-z) := by
  have hp : translatedProbe hτ x = osReflectProbe (translatedProbe hτ (osTimeReflect x)) := by
    ext z
    rw [osReflectProbe_apply,translatedProbe_apply,translatedProbe_apply]
    have hh : ‖osTimeReflect x-osTimeReflect z‖=‖x-z‖ := by
      simpa only [dist_eq_norm] using osTimeReflectionIsometry.dist_map x z
    simp only [density,wilsonHeatWindow,hh]
  rw [heatVector,hp,osBoundaryProbeVector_reflect_both]
  exact heatVector_pair hm hτ u (osTimeReflect x)

private theorem translated_fourier {τ : ℝ} (hτ : 0<τ) (x k : OSFourSpace) :
    𝓕 (translatedProbe hτ x) k =
      Real.fourierChar (inner ℝ (-x) k) • 𝓕 (originProbe hτ) k :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ OSFourSpace)
    (originProbe hτ) (-x)) k

private theorem translated_fourier_cont {τ : ℝ} (hτ : 0<τ) (k : OSFourSpace) :
    Continuous (fun x => 𝓕 (translatedProbe hτ x) k) := by
  simp_rw [translated_fourier,Circle.smul_def]
  have h : Continuous (fun x : OSFourSpace => (Real.fourierChar (inner ℝ (-x) k) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.neg.inner continuous_const))
  exact h.smul continuous_const

private theorem heatVector_inner_continuous {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) :
    Continuous (fun z : OSFourSpace × OSFourSpace =>
      inner ℝ (heatVector hm hτ z.1) (heatVector hm hτ z.2)) := by
  simp_rw [heatVector,ordinary_inner]
  let F := fun (z : OSFourSpace × OSFourSpace) (k : OSFourSpace) =>
    conj (𝓕 (translatedProbe hτ z.1) k) * (osCovWeight m 0 k : ℂ) * 𝓕 (translatedProbe hτ z.2) k
  let bound := fun k => ‖conj (𝓕 (originProbe hτ) k) * (osCovWeight m 0 k : ℂ) * 𝓕 (originProbe hτ) k‖
  apply Complex.continuous_re.comp
  apply continuous_of_dominated (F:=F) (bound:=bound)
  · intro z
    exact (osOrdinaryBlock_integrable hm le_rfl (translatedProbe hτ z.1)
      (translatedProbe hτ z.2)).aestronglyMeasurable
  · intro z
    filter_upwards with k
    simp [F,bound,translated_fourier,Circle.norm_smul]
  · exact (osOrdinaryBlock_integrable hm le_rfl (originProbe hτ) (originProbe hτ)).norm
  · filter_upwards with k
    have h := translated_fourier_cont hτ k
    exact ((Complex.continuous_conj.comp (h.comp continuous_fst)).mul continuous_const).mul
      (h.comp continuous_snd)

/-- Translations act continuously in the massive covariance form norm. -/
theorem heatVector_continuous {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) :
    Continuous (heatVector hm hτ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let f := heatVector hm hτ
  have hc := heatVector_inner_continuous hm hτ
  have hn : Continuous (fun y => ‖f y-f x‖^2) := by
    simp_rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq]
    exact ((hc.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))).add continuous_const
  have h : Continuous (fun y => ‖f y-f x‖) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.comp hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero] using h.tendsto x

theorem density_data {τ : ℝ} (hτ : 0<τ) :
    Continuous (density τ) ∧ (∀ x, density τ (osTimeReflect x) = density τ x) ∧
      ∃ B : ℝ, ∀ x, 0 < density τ x ∧ density τ x ≤ B := by
  refine ⟨?_,?_,((4*Real.pi*τ)^2)⁻¹,fun x => ⟨?_,?_⟩⟩
  · unfold density wilsonHeatWindow
    fun_prop
  · intro x
    simp only [density,wilsonHeatWindow,osTimeReflect_norm]
  · exact mul_pos (by positivity) (wilson_heat_window_pos _ _)
  · apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (by positivity))) (sq_nonneg _))

end UV.CarrierTilt
