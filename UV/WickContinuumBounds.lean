import UV.ContinueOSMassiveWick

/-! The Wick potential and its normalized tilt on the continuum massive Gaussian
law. The lower energy estimate is pointwise for its switched integral. The
partition bounds and its zero right derivative use centering on that same law. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace UV

/-- The switched potential of the jointly measurable transferred point field. -/
def osContinuumWickPotential {Ω : Type*} (v : ℝ) (ζ : OSFourSpace → ℝ)
    (Z : OSFourSpace → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ x, ζ x * osWickQuartic v (Z x ω)

/-- Almost every sample has an absolutely integrable spatial density. Its
integral is a centered integrable random variable, with the manuscript's
pointwise lower bound. -/
theorem osContinuumWick_energy {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m r : ℝ} {ζ : OSFourSpace → ℝ} (hc : Continuous ζ) (hk : HasCompactSupport ζ) (hn : 0 ≤ ζ)
    {F : OSQuarticSlot → Ω → ℝ} (hW : OSWickMoments ν F (osQuarticCovariance m r))
    (hZ : Measurable (fun p : OSFourSpace × Ω => F (.inr p.1) p.2)) :
    let v := osCoincidence m r
    let Z := fun (x : OSFourSpace) => F (.inr x)
    let W := osContinuumWickPotential v ζ Z
    (∀ᵐ ω ∂ν, Integrable (fun x => ζ x * osWickQuartic v (Z x ω))) ∧
      Measurable W ∧ Integrable W ν ∧ (∫ ω, W ω ∂ν) = 0 ∧ (∀ ω, -(v^2/4 * ∫ x, ζ x) ≤ W ω) := by
  intro v Z W
  let D := fun x ω => ζ x * osWickQuartic v (Z x ω)
  have hiζ : Integrable ζ := hc.integrable_of_hasCompactSupport hk
  have hv (x : OSFourSpace) : osQuarticCovariance m r (.inr x) (.inr x) = v := by
    simp [osQuarticCovariance, osCoincidence, v]
  have hQ : Measurable (Function.uncurry fun x ω => osWickQuartic v (Z x ω)) :=
    (show Continuous (osWickQuartic v) by unfold osWickQuartic; fun_prop).measurable.comp hZ
  have hDmeas : Measurable (Function.uncurry D) := (hc.measurable.comp measurable_fst).mul hQ
  have hI (x : OSFourSpace) := osWickQuartic_square_mean hW (.inr x)
  simp only [hv] at hI
  have hD : Integrable (Function.uncurry D) (volume.prod ν) := by
    have h := osSpatialProduct_second_moments (A := fun _ : Ω => (1:ℝ)) (ζ := ζ)
      (C := v^4/24) hQ aestronglyMeasurable_const (by simp) hiζ
      (fun x => (hI x).1) (fun x => (hI x).2.le)
    simpa only [one_mul] using h
  refine ⟨hD.prod_left_ae,hDmeas.stronglyMeasurable.integral_prod_left.measurable,
    hD.integral_prod_right,?_,?_⟩
  · apply osSpatialPotential_center (D := D) hD
    filter_upwards with x
    change (∫ ω, ζ x * osWickQuartic v (F (.inr x) ω) ∂ν) = 0
    rw [integral_const_mul, ←hv x, osWickQuartic_centered_mean hW, mul_zero]
  · intro ω
    by_cases hi : Integrable (D · ω)
    · have h := integral_mono (hiζ.const_mul (-(v^2/4))) hi (fun x => by
        have h := osWick_quartic_density_lower (hn x) v (Z x ω)
        dsimp [D,osWickQuartic]
        linarith)
      rw [integral_const_mul] at h
      simpa only [neg_mul] using h
    · change _ ≤ ∫ x, D x ω
      rw [integral_undef hi]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (integral_nonneg hn))

/-- One continuum law works simultaneously for all nonnegative couplings.
The partition is tangent to 1 on the right at zero. Every integrable free
observable stays integrable under the normalized law, in particular every
polynomial in the massive covariance-form domain. -/
theorem osContinuumWick_partition {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    {ζ : OSFourSpace → ℝ} (hc : Continuous ζ) (hk : HasCompactSupport ζ) (hn : 0 ≤ ζ) :
    ∃ (ν : Measure OSMassiveSamples) (F : OSQuarticSlot → OSMassiveSamples → ℝ),
      IsProbabilityMeasure ν ∧ OSWickMoments ν (fun h z => z h) osMassiveHilbertCovariance.entry ∧
      OSWickMoments ν F (osQuarticCovariance m r) ∧
      (∀ i, F i =ᵐ[ν] (fun z => z (osQuarticFormSlot hm hr i))) ∧
      Measurable (fun p : OSFourSpace × OSMassiveSamples => F (.inr p.1) p.2) ∧
      let v := osCoincidence m r
      let Z := fun (x : OSFourSpace) => F (.inr x)
      let W := osContinuumWickPotential v ζ Z
      let L := v^2/4 * ∫ x, ζ x
      (∀ᵐ z ∂ν, Integrable (fun x => ζ x * osWickQuartic v (Z x z))) ∧
      Integrable W ν ∧ (∫ z, W z ∂ν) = 0 ∧ (∀ z, -L ≤ W z) ∧
      HasDerivWithinAt (osGibbsPartition ν W) 0 (Ioi 0) 0 ∧
      ∀ g : ℝ, 0 ≤ g → IsProbabilityMeasure (osGibbsMeasure ν W g) ∧
        1 ≤ osGibbsPartition ν W g ∧ osGibbsPartition ν W g ≤ Real.exp (g*L) ∧
        (∀ A, Integrable A ν → Integrable (A : OSMassiveSamples → ℝ) (osGibbsMeasure ν W g)) ∧
        ∀ p : MvPolynomial OSMassiveFormSpace ℝ,
          Integrable (fun z => MvPolynomial.eval z p) (osGibbsMeasure ν W g) := by
  obtain ⟨ν,F,hν,hform,hW,hslot,hZ⟩ := osMassiveWick_joint_law hm hr
  refine ⟨ν,F,hν,hform,hW,hslot,hZ,?_⟩
  intro v Z W L
  obtain ⟨habs,hmW,hi,hcenter,hlow⟩ := osContinuumWick_energy hc hk hn hW hZ
  have hl : ∀ᵐ z ∂ν, -L ≤ W z := Eventually.of_forall hlow
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg hn)
  refine ⟨habs,hi,hcenter,hlow,?_,?_⟩
  · have hd := osGibbsNumerator_hasRightDeriv (V := W) hmW.aemeasurable (integrable_const (1:ℝ))
      (by simpa using hi) hl hL
    have he : osGibbsNumerator ν W (fun _ => 1) = osGibbsPartition ν W := by
      funext g
      simp [osGibbsNumerator,osGibbsPartition]
    change (∫ z, W z ∂ν) = 0 at hcenter
    simpa only [he,one_mul,hcenter,neg_zero] using hd
  · intro g hg
    have hA (A : OSMassiveSamples → ℝ) (ha : Integrable A ν) := osGibbsMeasure_integrable hmW ha hl hg
    exact ⟨osGibbsMeasure_probability hmW.aemeasurable hl hg,
      osGibbsPartition_ge_one_of_centered hi hl hg hcenter,osGibbsPartition_le hmW.aemeasurable hl hg,
      hA,fun p => hA _ (osPolynomial_of_mixed_moments hform.integrable p)⟩

end UV
