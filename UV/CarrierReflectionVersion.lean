import UV.CarrierReflection
noncomputable section
open MeasureTheory Set Filter
namespace UV.CarrierTilt

/-- The statement holds with *any* jointly measurable version of the
Gaussian heat coordinates. The action agrees almost surely, so the
normalized tilted measures agree exactly. -/
theorem carrier_reflect_version {μ : Measure Ω} (hμ : Free μ)
    {m τ : ℝ} (hm : 0<m) (hτ : 0<τ)
    {χ : OSFourSpace → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hp : ∃ x, 0 < χ x)
    {Y : Ω → OSFourSpace → ℝ} (mY : Measurable (Function.uncurry Y))
    (hY : ∀ x, ∀ᵐ z ∂μ, Y z x = z (heatVector hm hτ x)) :
    (∀ᵐ z ∂μ, Integrable (fun x => χ x * Y z x ^ 4)) ∧
      ∀ lam : ℝ, 0 < lam →
        0 < osGibbsPartition μ (action χ Y) lam ∧
        IsProbabilityMeasure (osGibbsMeasure μ (action χ Y) lam) ∧
        NegativeCylinder hm (osGibbsMeasure μ (action χ Y) lam) := by
  haveI := free_probability hμ
  obtain ⟨W,mW,hW,iW,h⟩ := carrier_reflect_on_free hμ hm hτ hc hk hn hp
  have he : ∀ᵐ z ∂μ, ∀ᵐ x ∂volume, W z x = Y z x := by
    apply (Measure.ae_ae_comm (p:=fun z x => W z x = Y z x)
      (measurableSet_eq_fun mW mY)).mpr
    filter_upwards with x
    filter_upwards [hW x,hY x] with z hz hy using hz.trans hy.symm
  have he' : ∀ᵐ z ∂μ, (fun x => χ x * W z x ^ 4) =ᵐ[volume] (fun x => χ x * Y z x ^ 4) := by
    filter_upwards [he] with z hz
    filter_upwards [hz] with x hx
    rw [hx]
  constructor
  · filter_upwards [he',iW] with z hz iz using iz.congr hz
  intro lam hl
  have hw : osGibbsWeight (action χ W) lam =ᵐ[μ] osGibbsWeight (action χ Y) lam := by
    filter_upwards [he'] with z hz
    exact congrArg (fun r => Real.exp (-(lam*r))) (integral_congr_ae hz)
  have hp' : osGibbsPartition μ (action χ W) lam = osGibbsPartition μ (action χ Y) lam :=
    integral_congr_ae hw
  have hm' : osGibbsMeasure μ (action χ W) lam = osGibbsMeasure μ (action χ Y) lam := by
    apply withDensity_congr_ae
    filter_upwards [hw] with z hz
    rw [hz,hp']
  rw [←hp',←hm']
  exact h lam hl
end UV.CarrierTilt
