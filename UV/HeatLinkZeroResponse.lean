import UV.HeatLinkZeroIntegral
import UV.HeatLinkLogSewing

/-! At zero external momentum both the full contact-complete two-leg
vertex and the integral of the actual free log determinant Hessian vanish.
The integral is with respect to all four real sector coordinates. -/
noncomputable section
open Real MeasureTheory UV.SectorPlane UV.HeatLinkMarks
open scoped SchwartzMap RealInnerProductSpace
namespace UV.HeatLinkDeterminant

def freeLogDensity (m a : ℝ) (k : K) :=
  log (((m:ℂ)⁻¹ • freeDiracSymbol m (exp (-a^2*‖k‖^2) • k)).det.re)

theorem free_det_on_chart {m : ℝ} (hm : 0<m) (a : ℝ) (k : K) :
    ((m:ℂ)⁻¹ • freeDiracSymbol m (exp (-a^2*‖k‖^2) • k)).det =
      (((1+‖k‖^2/m^2*exp (-2*a^2*‖k‖^2))^2 : ℝ):ℂ) := by
  simpa only [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.apply_symm_apply]
    using relative_free_symbol_det hm a (HeatMaxwell.heatSectorCoordinates.symm k)

private theorem schwartz_det {m a : ℝ} (hm : 0<m) (ha : 0<a) :
    ∃ f : 𝓢(K,ℝ), (∀ k, 0≤f k) ∧ freeLogDensity m a = fun k => log (1+f k) := by
  let T : K ≃L[ℝ] K := (LinearEquiv.smulOfUnit (M:=K) (Units.mk0 a ha.ne')).toContinuousLinearEquiv
  let P : 𝓢(K,K) := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.id ℝ K).hasTemperateGrowth (SchwartzMap.compCLMOfContinuousLinearEquiv
      ℝ T GaussianSymbol.gaussian)
  let u : 𝓢(K,ℝ) := (m^2)⁻¹ • SchwartzMap.bilinLeftCLM (innerSL ℝ) P.hasTemperateGrowth P
  have hu (k : K) : u k = ‖k‖^2/m^2*exp (-2*a^2*‖k‖^2) := by
    change (m^2)⁻¹ * ⟪P k,P k⟫ = _
    rw [real_inner_self_eq_norm_sq]
    change (m^2)⁻¹ * ‖exp (-‖a • k‖^2) • k‖^2 = _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg (exp_pos _).le,
      mul_pow,mul_pow,←exp_nat_mul]
    norm_num
    rw [←mul_assoc 2 (a^2)]
    ring
  let f : 𝓢(K,ℝ) := u + u + SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) u.hasTemperateGrowth u
  have he (k) : f k = u k + u k + u k * u k := rfl
  refine ⟨f,fun k => ?_,?_⟩
  · rw [he,hu]; positivity
  · funext k
    rw [freeLogDensity,free_det_on_chart hm,Complex.ofReal_re,he,hu]
    congr 1
    ring

theorem zero_hessian {m a : ℝ} (hm : 0<m) (ha : 0<a) (u v : K) :
    Integrable (hessian (freeLogDensity m a) u v) ∧
      (∫ k, hessian (freeLogDensity m a) u v k) = 0 := by
  obtain ⟨f,hf,eq⟩ := schwartz_det hm ha
  rw [eq]
  exact log_hessian_zero f hf u v

theorem zero_response {m a : ℝ} (hm : 0<m) (ha : 0<a) (e : ℝ)
    (u : Fin 2 → UnitVector K) (i : Fin 2) :
    polarizedLogVertex a m e i u 0 =
      ((-e^2 * (∫ k, hessian (freeLogDensity m a) (u 0).val (u 1).val k) / (2*π)^4 : ℝ):ℂ) ∧
    polarizedLogVertex a m e i u 0 = 0 := by
  obtain ⟨C,_,hc⟩ := polarizedLogVertex_each_leg (by decide : 0<2) ha hm
  have h := hc e i u 0 (by simp)
  simp [softLeg] at h
  rw [(zero_hessian hm ha (u 0).val (u 1).val).2]
  simp [h]
end UV.HeatLinkDeterminant
