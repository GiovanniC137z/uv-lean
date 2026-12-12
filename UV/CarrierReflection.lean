import UV.CarrierShiftContrast
import UV.CarrierGaussianField
import UV.RevisionOSGibbs

/-! Failure of the interacting reflected norm at every positive coupling
(prop:carrier-reflect-uv).

In the locked Euclidean chart use one local boundary test and its time
reflection. The two Cameron vectors are orthogonal before switching.
An odd exponential difference therefore has a reflected numerator equal
to a four-term contrast of translated *complete* partition functions.
The near-plane probes can be chosen to make the contrast strictly
negative at any fixed positive coupling. Truncation preserves that sign,
giving a bounded one-coordinate observable at strictly positive time.

The positive compact switch need only be continuous. In particular this
applies to the smooth even switches of the proposition. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology ENNReal NNReal InnerProductSpace
namespace UV.CarrierTilt


def action (χ : OSFourSpace → ℝ) (Y : Ω → OSFourSpace → ℝ) (z : Ω) :=
  ∫ x, χ x * Y z x ^ 4

theorem action_measurable {χ : OSFourSpace → ℝ} (hc : Continuous χ)
    {Y : Ω → OSFourSpace → ℝ} (mY : Measurable (Function.uncurry Y)) :
    Measurable (action χ Y) := by
  have h : Measurable (fun p : Ω × OSFourSpace => χ p.2 * Y p.1 p.2 ^ 4) :=
    (hc.measurable.comp measurable_snd).mul (mY.pow_const _)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem action_finite {χ : OSFourSpace → ℝ} (hc : Continuous χ) (hn : ∀ x, 0 ≤ χ x)
    (f : OSFourSpace → ℝ) (hf : Integrable (fun x => f x^4) (cutoffLaw χ)) :
    Integrable (fun x => χ x * f x^4) := by
  rw [cutoffLaw,integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)] using hf

/-- The actual clipped witness, in the exact normalized probability law.
The underlying probe is real, smooth, compactly supported in the open
positive half, and belongs to the ordinary boundary-field source. -/
def NegativeCylinder {m : ℝ} (hm : 0<m) (ν : Measure Ω) : Prop :=
  ∃ (f : OSProbe) (g : ℝ → ℝ), HasCompactSupport f ∧ (∀ x, (f x).im = 0) ∧
    tsupport f ⊆ {x | 0 < x 0} ∧ Measurable g ∧ (∃ C : ℝ, ∀ a, |g a| ≤ C) ∧
    (∫ z, g (z (osBoundaryProbeVector hm f)) *
      g (z (osBoundaryProbeVector hm (osReflectProbe f))) ∂ν) < 0

theorem carrier_reflect_on_free {μ : Measure Ω} (hμ : Free μ)
    {m τ : ℝ} (hm : 0<m) (hτ : 0<τ)
    {χ : OSFourSpace → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hp : ∃ x, 0 < χ x) :
    ∃ Y : Ω → OSFourSpace → ℝ, Measurable (Function.uncurry Y) ∧
      (∀ x, ∀ᵐ z ∂μ, Y z x = z (heatVector hm hτ x)) ∧
      (∀ᵐ z ∂μ, Integrable (fun x => χ x * Y z x ^ 4)) ∧
      ∀ lam : ℝ, 0 < lam →
        0 < osGibbsPartition μ (action χ Y) lam ∧
        IsProbabilityMeasure (osGibbsMeasure μ (action χ Y) lam) ∧
        NegativeCylinder hm (osGibbsMeasure μ (action χ Y) lam) := by
  haveI := free_probability hμ
  obtain ⟨hfin,hne,⟨D,hD,hs⟩,ha⟩ := cutoff_law_data hc hk hn hp
  obtain ⟨Y,mY,hY,iY⟩ := gaussian_field hμ _ (heatVector_continuous hm hτ) _ D hD hs
  refine ⟨Y,mY,hY,iY.mono (fun z hz => action_finite hc hn _ hz),?_⟩
  intro lam hl
  have hA := action_measurable hc mY
  have hL : ∀ᵐ z ∂μ, -(0:ℝ) ≤ action χ Y z := by
    rw [neg_zero]
    exact Eventually.of_forall fun _ => integral_nonneg fun x => mul_nonneg (hn x) (by positivity)
  have hZ := osGibbsPartition_pos hA.aemeasurable hL hl.le
  refine ⟨hZ,osGibbsMeasure_probability hA.aemeasurable hL hl.le,?_⟩
  obtain ⟨u,g,hg,hb,hneg⟩ := negative_cylinder hμ hD hs hm hτ hl Y mY hY iY
  have hcpt : HasCompactSupport u.probe :=
    u.compact.comp_left (g:=Complex.ofReal) Complex.ofReal_zero
  have hsupp := osMassiveLocal_tsupport m u.probe
  refine ⟨osMassiveLocal m u.probe,g,hcpt.of_isClosed_subset (isClosed_tsupport _) hsupp,
    osMassiveLocal_real m u.probe (fun _ => rfl),hsupp.trans u.probe_support,hg,hb,?_⟩
  rw [osGibbsMeasure_expectation hA hL hl.le,osGibbsExpectation]
  apply div_neg_of_neg_of_pos _ hZ
  have he : osGibbsWeight (action χ Y) lam = shiftedWeight (cutoffLaw χ) lam Y 0 := by
    funext z
    simp only [osGibbsWeight,action,shiftedWeight,Pi.zero_apply,add_zero,neg_mul,ha (Y z)]
  rw [osGibbsNumerator,he]
  exact hneg

/-- Unconditional existence of the free law and interaction field, with
a negative bounded cylinder witness for each positive coupling. -/
theorem carrier_reflect {m τ : ℝ} (hm : 0<m) (hτ : 0<τ)
    {χ : OSFourSpace → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hp : ∃ x, 0 < χ x) :
    ∃ (μ : Measure Ω) (Y : Ω → OSFourSpace → ℝ), Free μ ∧ IsProbabilityMeasure μ ∧
      Measurable (Function.uncurry Y) ∧
      (∀ x, ∃ f : OSProbe, (∀ z, f z = (density τ (x-z) : ℂ)) ∧
        ∀ᵐ z ∂μ, Y z x = z (osBoundaryProbeVector hm f)) ∧
      (∀ᵐ z ∂μ, Integrable (fun x => χ x * Y z x ^ 4)) ∧
      ∀ lam : ℝ, 0 < lam →
        0 < osGibbsPartition μ (action χ Y) lam ∧
        IsProbabilityMeasure (osGibbsMeasure μ (action χ Y) lam) ∧
        NegativeCylinder hm (osGibbsMeasure μ (action χ Y) lam) := by
  letI : Inhabited OSMassiveFormSpace := ⟨0⟩
  obtain ⟨μ,hμ,_⟩ := osPositiveGaussianProcess osMassiveHilbertCovariance
  obtain ⟨Y,mY,hY,iY,h⟩ := carrier_reflect_on_free hμ hm hτ hc hk hn hp
  refine ⟨μ,Y,hμ,free_probability hμ,mY,?_,iY,h⟩
  intro x
  obtain ⟨f,hf,he⟩ := heatVector_smearing hm hτ x
  exact ⟨f,hf,he ▸ hY x⟩

end UV.CarrierTilt
