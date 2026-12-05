import UV.WickBoundaryProbe

/-! The normalized fixed-depth Wick reflection test for independently chosen
positive-time boundary probes on the same full continuum Gaussian law. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace UV

/-- The centered quadratic reflection observable, evaluated on actual boundary
coordinates indexed by massive covariance-form vectors. -/
def osIndependentWickObservable {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (u h : OSPositiveTimeTest) (z : OSMassiveSamples) : ℝ :=
  let s := osIndependentFormSlot hm hr u h
  let a := s (.inl .reflectedLocal)
  let b := s (.inl .reflectedBump)
  let c := s (.inl .localProbe)
  let d := s (.inl .bump)
  (z a*z b-⟪a,b⟫_ℝ)*(z c*z d-⟪c,d⟫_ℝ)

/-- Writing the reflected norm with one common free centering scalar recovers
exactly the product of the reflected observable with the original observable. -/
theorem osIndependentWickObservable_oneCenter {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (u h : OSPositiveTimeTest) (z : OSMassiveSamples) :
    let f := osMassiveLocal m u.probe
    let p := osBoundaryProbeVector hm
    let center := ⟪p f,p h.probe⟫_ℝ
    osIndependentWickObservable hm hr u h z =
      (z (p (osReflectProbe f))*z (p (osReflectProbe h.probe))-center) *
      (z (p f)*z (p h.probe)-center) := by
  simp only [osIndependentWickObservable,osIndependentFormSlot,osIndependentTestProbe,
    osBoundaryProbeVector_reflect_both]

/-- Four-point switched contraction with the spatial factors in manuscript order. -/
def osIndependentWickSlope (m r : ℝ) (ζ : OSFourSpace → ℝ) (u h : OSPositiveTimeTest) : ℝ :=
  -(∫ x, ζ x * (osPoissonTransfer r u.reflected x * osPoissonTransfer r u.value x *
    osGreenPoissonTransfer m r h.reflected x * osGreenPoissonTransfer m r h.value x))

private def independentField {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest)
    (Z : OSFourSpace → OSMassiveSamples → ℝ) : OSQuarticSlot → OSMassiveSamples → ℝ
  | .inl i, z => z (osIndependentFormSlot hm hr u h (.inl i))
  | .inr x, z => Z x z

private theorem independentWickMoments {m r : ℝ} {ν : Measure OSMassiveSamples}
    (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest) {Z : OSFourSpace → OSMassiveSamples → ℝ}
    (hmom : OSWickMoments ν (fun i z => z i) osMassiveHilbertCovariance.entry)
    (hmod : ∀ x, Z x =ᵐ[ν] fun z => z (osQuarticFormSlot hm hr (.inr x))) :
    let s := osIndependentFormSlot hm hr u h
    OSWickMoments ν (independentField hm hr u h Z) (fun i j => ⟪s i,s j⟫_ℝ) := by
  intro s
  let G := independentField hm hr u h Z
  have he (i : OSQuarticSlot) : G i =ᵐ[ν] (fun z => z (s i)) := by
    cases i with
    | inl i => exact EventuallyEq.rfl
    | inr x => exact hmod x
  have heL (l : List OSQuarticSlot) : osMonomial G l =ᵐ[ν] osMonomial (fun i (z : OSMassiveSamples) => z (s i)) l := by
    induction l with
    | nil => exact EventuallyEq.rfl
    | cons i l ih => exact (he i).mul ih
  have h := hmom.reindex s
  exact ⟨fun l => (h.integrable l).congr (heL l).symm,
    fun n l hlen => (integral_congr_ae (heL l)).trans (h.moment n l hlen)⟩

theorem osIndependentWickSlope_neg {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {ζ : OSFourSpace → ℝ}
    (hc : Continuous ζ) (hk : HasCompactSupport ζ) (hn : 0 ≤ ζ) (hz : ∃ x, 0 < ζ x) (u h : OSPositiveTimeTest) :
    osIndependentWickSlope m r ζ u h < 0 := by
  let P := osIndependentTransfer m r u h
  let H := fun x => P .reflectedLocal x * P .localProbe x * P .reflectedBump x * P .bump x
  have ht := osIndependentTransfer_positive hm hr u h
  have hH : Continuous H := ((((ht .reflectedLocal).1).mul (ht .localProbe).1).mul (ht .reflectedBump).1).mul (ht .bump).1
  have hp (x) : 0 < H x := mul_pos (mul_pos (mul_pos ((ht .reflectedLocal).2 x) ((ht .localProbe).2 x))
    ((ht .reflectedBump).2 x)) ((ht .bump).2 x)
  obtain ⟨x,hx⟩ := hz
  exact neg_lt_zero.mpr (integral_pos_of_integrable_nonneg_nonzero (hc.mul hH)
    ((hc.mul hH).integrable_of_hasCompactSupport hk.mul_right)
    (fun y => mul_nonneg (hn y) (hp y).le) (mul_pos hx (hp x)).ne')

private theorem normalizedReflection {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V A : Ω → ℝ} {L S : ℝ} (hmV : Measurable V) (hiV : Integrable V ν) (hiA : Integrable A ν)
    (hiAV : Integrable (fun z => A z * V z) ν) (hL : ∀ᵐ z ∂ν, -L ≤ V z) (hL₀ : 0 ≤ L)
    (hnull : (∫ z, A z ∂ν) = 0) (hins : (∫ z, A z*V z ∂ν) = -S) (hneg : S < 0) :
    let Q := fun g => ∫ z, A z ∂osGibbsMeasure ν V g
    Q 0 = 0 ∧ HasDerivWithinAt Q S (Ioi 0) 0 ∧ S < 0 ∧ ∀ᶠ g : ℝ in 𝓝[Ioi 0] 0, Q g < 0 := by
  intro Q
  have hd := osGibbsExpectation_hasRightDeriv_of_null hiV hiA hiAV hL hL₀ hnull
  have hs := osGibbsExpectation_eventually_neg_of_null hiV hiA hiAV hL hL₀ hnull (hins ▸ neg_pos.mpr hneg)
  rw [hins,neg_neg] at hd
  have he {g : ℝ} (hg : 0 ≤ g) : Q g = osGibbsExpectation ν V A g := osGibbsMeasure_expectation hmV hL hg
  have heq : Q =ᶠ[𝓝[Ioi 0] 0] osGibbsExpectation ν V A :=
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).mono (fun g hg => he (le_of_lt hg))
  refine ⟨?_,hd.congr_of_eventuallyEq heq (he le_rfl),hneg,?_⟩
  · rw [he le_rfl]
    simp [osGibbsExpectation,osGibbsNumerator,osGibbsWeight,hnull]
  · filter_upwards [heq,hs] with g hq hg
    simpa only [hq] using hg

/-- A single continuum field and a single switched potential work for every
pair of nonzero nonnegative smooth compact probes strictly in the oriented
positive half-space. For each pair, the reflected norm vanishes at zero,
its right derivative is the exact strictly negative integral, and all small
positive couplings violate reflection positivity on the normalized measure. -/
theorem osIndependentWick_continuum {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {ζ : OSFourSpace → ℝ}
    (hc : Continuous ζ) (hk : HasCompactSupport ζ) (hn : 0 ≤ ζ) (hz : ∃ x, 0 < ζ x) :
    ∃ (ν : Measure OSMassiveSamples) (F : OSQuarticSlot → OSMassiveSamples → ℝ),
      IsProbabilityMeasure ν ∧ OSWickMoments ν (fun h z => z h) osMassiveHilbertCovariance.entry ∧
      OSWickMoments ν F (osQuarticCovariance m r) ∧
      (∀ i, F i =ᵐ[ν] (fun z => z (osQuarticFormSlot hm hr i))) ∧
      Measurable (fun p : OSFourSpace × OSMassiveSamples => F (.inr p.1) p.2) ∧
      let W := osContinuumWickPotential (osCoincidence m r) ζ (fun x => F (.inr x))
      (∀ g, 0 ≤ g → IsProbabilityMeasure (osGibbsMeasure ν W g)) ∧
      ∀ u h : OSPositiveTimeTest,
        let A := osIndependentWickObservable hm hr u h
        let Q := fun g => ∫ z, A z ∂osGibbsMeasure ν W g
        Q 0 = 0 ∧ HasDerivWithinAt Q (osIndependentWickSlope m r ζ u h) (Ioi 0) 0 ∧
        osIndependentWickSlope m r ζ u h < 0 ∧ ∀ᶠ g : ℝ in 𝓝[Ioi 0] 0, Q g < 0 := by
  obtain ⟨ν,F,hν,hform,hW,hslot,hZ⟩ := osMassiveWick_joint_law hm hr
  refine ⟨ν,F,hν,hform,hW,hslot,hZ,?_⟩
  intro W
  let v := osCoincidence m r
  let L := v^2/4 * ∫ x, ζ x
  obtain ⟨_,hmW,hiW,_,hlower⟩ := osContinuumWick_energy hc hk hn hW hZ
  have hl : ∀ᵐ z ∂ν, -L ≤ W z := Eventually.of_forall hlower
  have hL : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg hn)
  refine ⟨fun _ hg => osGibbsMeasure_probability hmW.aemeasurable hl hg,?_⟩
  intro u h A Q
  let s := osIndependentFormSlot hm hr u h
  let K := fun i j => ⟪s i,s j⟫_ℝ
  let G := independentField hm hr u h (fun x => F (.inr x))
  let a : OSQuarticSlot := .inl .reflectedLocal
  let b : OSQuarticSlot := .inl .reflectedBump
  let c : OSQuarticSlot := .inl .localProbe
  let d : OSQuarticSlot := .inl .bump
  have hG : OSWickMoments ν G K := independentWickMoments hm hr u h hform (fun x => hslot (.inr x))
  have hv (x : OSFourSpace) : K (.inr x) (.inr x) = v := by
    change ⟪osQuarticFormSlot hm hr (.inr x),osQuarticFormSlot hm hr (.inr x)⟫_ℝ = _
    simp [osQuarticFormSlot_inner,osQuarticCovariance,v,osCoincidence]
  have hnul := osIndependentProbe_null hm hr u h
  have hnA : (∫ z, A z ∂ν) = 0 := osWick_centeredQuadratic_free_norm hG a b c d hnul.1 hnul.2.1
  have hA := osWickQuadratic_L2 hG a b c d
  have hiζ : Integrable ζ := hc.integrable_of_hasCompactSupport hk
  have hI (x : OSFourSpace) := osWickQuartic_square_mean hG (.inr x)
  simp only [hv] at hI
  have hmeas : Measurable (Function.uncurry fun x z => osWickQuartic v (G (.inr x) z)) :=
    (show Continuous (osWickQuartic v) by unfold osWickQuartic; fun_prop).measurable.comp hZ
  have hAW := osSpatialProduct_second_moments (A := A) (C := v^4/24) hmeas hA.1.1 hA.2 hiζ
    (fun x => (hI x).1) (fun x => (hI x).2.le)
  have hins := osSpatial_wick_quartic_insertion hG a b c d Sum.inr ζ (by simpa only [hv] using hAW)
  have hex : (∫ z, A z * W z ∂ν) = -(osIndependentWickSlope m r ζ u h) := by
    simp only [hv] at hins
    refine hins.trans ?_
    rw [osIndependentWickSlope,neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    change ζ x * (⟪s (.inl .reflectedLocal),s (.inr x)⟫_ℝ *
      ⟪s (.inl .reflectedBump),s (.inr x)⟫_ℝ * ⟪s (.inl .localProbe),s (.inr x)⟫_ℝ *
      ⟪s (.inl .bump),s (.inr x)⟫_ℝ) = _
    simp only [s,osIndependentProbe_point,osIndependentTransfer]
    ring
  have hnS := osIndependentWickSlope_neg hm hr hc hk hn hz u h
  have hiAW : Integrable (fun z => A z*W z) ν := (osSpatialPotential_mixed_integral hAW).1
  exact normalizedReflection (V := W) (A := A) hmW hiW hA.1 hiAW hl hL hnA hex hnS

/-- The unsubtracted quartic keeps a tadpole with coefficient one half.
The same type of massive continuum field works for every positive-time
probe. The normalized expectation is an actual tilted-measure integral. -/
theorem osIndependentRaw_continuum {m r : ℝ} (hm : 0 < m) (hr : 0 < r) {ζ : OSFourSpace → ℝ}
    (hc : Continuous ζ) (hk : HasCompactSupport ζ) (hn : 0 ≤ ζ) (hz : ∃ x, 0 < ζ x) :
    ∃ (ν : Measure OSMassiveSamples) (F : OSQuarticSlot → OSMassiveSamples → ℝ),
      IsProbabilityMeasure ν ∧ OSWickMoments ν (fun h z => z h) osMassiveHilbertCovariance.entry ∧
      OSWickMoments ν F (osQuarticCovariance m r) ∧
      (∀ i, F i =ᵐ[ν] (fun z => z (osQuarticFormSlot hm hr i))) ∧
      Measurable (fun p : OSFourSpace × OSMassiveSamples => F (.inr p.1) p.2) ∧
      let V := osSpatialPotential volume (fun x z => ζ x * F (.inr x) z ^ 4 / 24)
      (∀ᵐ z ∂ν, Integrable (fun x => ζ x * F (.inr x) z ^ 4 / 24)) ∧
      Integrable V ν ∧ (∀ z, 0 ≤ V z) ∧ (∀ g, 0 ≤ g → IsProbabilityMeasure (osGibbsMeasure ν V g)) ∧
      ∀ u : OSPositiveTimeTest,
        let f := osMassiveLocal m u.probe
        let A := fun (z : OSMassiveSamples) => z (osBoundaryProbeVector hm (osReflectProbe f)) * z (osBoundaryProbeVector hm f)
        let Q := fun g => ∫ z, A z ∂osGibbsMeasure ν V g
        let S := -(osCoincidence m r/2) * ∫ x, ζ x * (osPoissonTransfer r u.reflected x * osPoissonTransfer r u.value x)
        Q 0 = 0 ∧ HasDerivWithinAt Q S (Ioi 0) 0 ∧ S < 0 ∧ ∀ᶠ g : ℝ in 𝓝[Ioi 0] 0, Q g < 0 := by
  obtain ⟨ν,F,hν,hform,hW,hslot,hZ⟩ := osMassiveWick_joint_law hm hr
  refine ⟨ν,F,hν,hform,hW,hslot,hZ,?_⟩
  intro V
  let D := fun (x : OSFourSpace) z => ζ x * F (.inr x) z ^ 4 / 24
  let v := osCoincidence m r
  have hiζ : Integrable ζ := hc.integrable_of_hasCompactSupport hk
  have hv (x : OSFourSpace) : osQuarticCovariance m r (.inr x) (.inr x) = v := by
    simp [osQuarticCovariance, v, osCoincidence]
  have hD : Integrable (Function.uncurry D) (volume.prod ν) := by
    have h := osQuartic_product_integrable (A := fun _ : OSMassiveSamples => 1) (C := 105*v^4) hZ
      aestronglyMeasurable_const (by simp) hiζ (fun x => (osWick_eighth_point hW (.inr x)).1)
      (fun x => by rw [(osWick_eighth_point hW (.inr x)).2,hv])
    simpa only [one_mul] using h
  have hmD : Measurable (Function.uncurry D) := ((hc.measurable.comp measurable_fst).mul (hZ.pow_const 4)).div_const _
  have hmV : Measurable V := hmD.stronglyMeasurable.integral_prod_left.measurable
  have hl (z) : 0 ≤ V z := integral_nonneg fun x => div_nonneg (mul_nonneg (hn x) (by positivity)) (by norm_num)
  have hlow : ∀ᵐ z ∂ν, -(0:ℝ) ≤ V z := Eventually.of_forall (fun z => by simpa using hl z)
  refine ⟨hD.prod_left_ae,hD.integral_prod_right,hl,fun _ hg => osGibbsMeasure_probability hmV.aemeasurable hlow hg,?_⟩
  intro u f A Q S
  let s := osIndependentFormSlot hm hr u u
  let K := fun i j => ⟪s i,s j⟫_ℝ
  let G := independentField hm hr u u (fun x => F (.inr x))
  let a : OSQuarticSlot := .inl .reflectedLocal
  let c : OSQuarticSlot := .inl .localProbe
  have hG : OSWickMoments ν G K := independentWickMoments hm hr u u hform (fun x => hslot (.inr x))
  have hv' (x : OSFourSpace) : K (.inr x) (.inr x) = v := by
    change ⟪osQuarticFormSlot hm hr (.inr x),osQuarticFormSlot hm hr (.inr x)⟫_ℝ = _
    rw [osQuarticFormSlot_inner]; exact hv x
  have hnul : K a c = 0 := (osIndependentProbe_null hm hr u u).1
  have hnA : (∫ z, A z ∂ν) = 0 := by
    simpa only [osMonomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,osWickMoment,
      List.zipIdx,List.eraseIdx,List.sum_cons,List.sum_nil,add_zero,hnul,if_true,List.isEmpty_nil] using hG.moment 1 [a,c] (by simp)
  have hA : Integrable A ν := (hG.integrable [a,c]).congr (Eventually.of_forall fun z => by simp [osMonomial,A]; rfl)
  have hAV := osWick_raw_product_integrable hG a c Sum.inr hiζ hZ hv'
  have hiAV : Integrable (fun z => A z*V z) ν := (osSpatialPotential_mixed_integral hAV).1
  have hins := osSpatial_raw_quartic_insertion hG a c Sum.inr ζ hnul hAV
  have hex : (∫ z, A z * V z ∂ν) = -S := by
    refine hins.trans ?_
    change _ = -(-(v/2)*_)
    rw [neg_mul,neg_neg,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have ha := osIndependentProbe_point hm hr u u .reflectedLocal x
    have hc' := osIndependentProbe_point hm hr u u .localProbe x
    change K a (.inr x) = _ at ha
    change K c (.inr x) = _ at hc'
    rw [hv',ha,hc']
    change ζ x * (v * (osPoissonTransfer r u.reflected x * osPoissonTransfer r u.value x) / 2) = _
    ring
  have hp := osIndependentTransfer_positive hm hr u u
  have hH := (hp .reflectedLocal).1.mul (hp .localProbe).1
  obtain ⟨x,hx⟩ := hz
  have hi := integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure OSFourSpace)) (hc.mul hH)
    ((hc.mul hH).integrable_of_hasCompactSupport hk.mul_right)
    (fun y => mul_nonneg (hn y) ((mul_pos ((hp .reflectedLocal).2 y) ((hp .localProbe).2 y)).le))
    (mul_pos hx (mul_pos ((hp .reflectedLocal).2 x) ((hp .localProbe).2 x))).ne'
  have hS : S < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos (osCoincidence_pos hm hr))) hi
  exact normalizedReflection (V := V) (A := A) hmV hD.integral_prod_right hA hiAV hlow le_rfl hnA hex hS

/-- Pulling the switch and both tests back to a locked copy gives the same
numerical slope. The reflected physical-chart factor composes the chart with
the original oriented-time reflection, in the same order for both tests. -/
theorem SectorPlane.Plane.osIndependentWickSlope_chart {E : Type*} [Norm E] (diamond : SectorPlane.Plane E)
    {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (ζ : OSFourSpace → ℝ) (u h : OSPositiveTimeTest) :
    let e := diamond.osOrientedChart
    osIndependentWickSlope m r ζ u h =
      -(∫ x, ζ (e x) * (osPoissonTransfer r (u.value ∘ e ∘ osTimeReflect) x *
        osPoissonTransfer r (u.value ∘ e) x * osGreenPoissonTransfer m r (h.value ∘ e ∘ osTimeReflect) x *
        osGreenPoissonTransfer m r (h.value ∘ e) x)) := by
  intro e
  have he (p : OSPositiveTimeTest) : p.value ∘ e ∘ osTimeReflect = p.reflected ∘ e := by
    funext x
    change p.value (diamond.osOrientedChart (osTimeReflect x)) = p.value (osTimeReflect (diamond.osOrientedChart x))
    rw [diamond.osOrientedChart_commutes]
  rw [he u,he h]
  dsimp only [e]
  simp_rw [(diamond.osQuarticTransfer_chart hm hr u.reflected _).1,(diamond.osQuarticTransfer_chart hm hr u.value _).1,
    (diamond.osQuarticTransfer_chart hm hr h.reflected _).2,(diamond.osQuarticTransfer_chart hm hr h.value _).2]
  exact congrArg Neg.neg (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (fun x =>
    ζ x * (osPoissonTransfer r u.reflected x * osPoissonTransfer r u.value x *
      osGreenPoissonTransfer m r h.reflected x * osGreenPoissonTransfer m r h.value x))).symm

end UV
