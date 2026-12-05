import UV.WickContinuumBounds

/-! Covariance-form vectors and reflected support identities for arbitrary smooth
compact positive-time tests, including two independently chosen tests. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology SchwartzMap FourierTransform InnerProductSpace ComplexConjugate ContDiff

namespace UV

/-- A real smooth, compact, nonnegative nonzero probe strictly inside the
positive half-space of the oriented time chart. -/
structure OSPositiveTimeTest where
  value : OSFourSpace → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  nonneg : 0 ≤ value
  nonzero : ∃ x, 0 < value x
  positiveTime : tsupport value ⊆ {x | 0 < x 0}

/-- The positive-GT bump centered three units along the manuscript's unit time
axis is one member of the test class. -/
theorem osPositiveTimeTest_nonempty : Nonempty OSPositiveTimeTest :=
  ⟨⟨osPositiveBump, osPositiveBump.contDiff, osPositiveBump.hasCompactSupport, osPositiveBump.nonneg',
    osPositiveBump_nonzero, fun _ hx => lt_of_lt_of_le (zero_lt_one : (0:ℝ) < 1) (osPositiveBump_support hx)⟩⟩

def OSPositiveTimeTest.probe (u : OSPositiveTimeTest) : OSProbe :=
  (u.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp u.smooth)

theorem OSPositiveTimeTest.probe_support (u : OSPositiveTimeTest) :
    tsupport u.probe ⊆ {x | 0 < x 0} := by
  have he : Function.support u.probe = Function.support u.value := by
    ext x
    simp [Function.mem_support,OSPositiveTimeTest.probe]
  simpa only [tsupport,he] using u.positiveTime

theorem osBoundaryProbe_mem {m : ℝ} (hm : 0 < m) (p : OSProbe) :
    MemLp (osMassiveFormMultiplier m (𝓕 p)) 2 volume := by
  apply (osMassiveForm_mem_iff hm (SchwartzMap.fourierTransformCLM ℂ p).continuous.aestronglyMeasurable).mpr
  apply (osOrdinaryBlock_integrable hm le_rfl p p).re.congr
  filter_upwards with k
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

def osBoundaryProbeVector {m : ℝ} (hm : 0 < m) (p : OSProbe) : OSMassiveFormSpace :=
  (osBoundaryProbe_mem hm p).toLp _

private theorem formInner {m : ℝ} (hm : 0 < m) {f h : OSFourSpace → ℂ}
    (hf : MemLp (osMassiveFormMultiplier m f) 2 volume)
    (hh : MemLp (osMassiveFormMultiplier m h) 2 volume) :
    ⟪hf.toLp _, hh.toLp _⟫_ℝ = (∫ k, conj (f k) * (osCovWeight m 0 k : ℂ) * h k).re := by
  rw [L2.inner_def]
  have he : (∫ k, ⟪hf.toLp _ k, hh.toLp _ k⟫_ℝ) =
      (∫ k, ⟪hf.toLp _ k, hh.toLp _ k⟫_ℂ).re := by
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) (hf.toLp _) (hh.toLp _))
  rw [he]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with k hf' hh'
  rw [hf',hh', RCLike.inner_apply']
  let c := osCovWeight m 0 k
  have hs : (Real.sqrt c : ℂ)*(Real.sqrt c : ℂ) = (c:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (osCovWeight_bound hm le_rfl k).1
  change conj ((Real.sqrt c : ℂ) * f k) * ((Real.sqrt c : ℂ)*h k) = _
  rw [map_mul,Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt c : ℂ)*(Real.sqrt c : ℂ))*conj (f k)*h k := by ring
    _ = _ := by rw [hs]; ring

theorem osBoundaryProbeVector_reflected {m : ℝ} (hm : 0 < m) (p q : OSProbe) :
    ⟪osBoundaryProbeVector hm (osReflectProbe p),osBoundaryProbeVector hm q⟫_ℝ =
      (osReflectedBlock m 0 p q).re := by
  rw [osBoundaryProbeVector,osBoundaryProbeVector,formInner hm]
  simp only [osReflectedBlock,osReflectProbe_fourier]

/-- Simultaneous reflection of two boundary tests preserves their massive
covariance. In particular the centering constant in a reflected observable
is the same scalar as in the original observable. -/
theorem osBoundaryProbeVector_reflect_both {m : ℝ} (hm : 0 < m) (p q : OSProbe) :
    ⟪osBoundaryProbeVector hm (osReflectProbe p),osBoundaryProbeVector hm (osReflectProbe q)⟫_ℝ =
    ⟪osBoundaryProbeVector hm p,osBoundaryProbeVector hm q⟫_ℝ := by
  have he := congrArg Complex.re (osReflectedBlock_hermitian m 0 p (osReflectProbe q))
  rw [Complex.conj_re] at he
  rw [osBoundaryProbeVector_reflected, he, ←osBoundaryProbeVector_reflected hm,
    osReflectProbe_twice, real_inner_comm]

theorem osBoundaryProbeVector_point {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (p : OSProbe) (x : OSFourSpace) :
    ⟪osBoundaryProbeVector hm p,osQuarticFormSlot hm hr (.inr x)⟫_ℝ =
      (osPointSource m r p x).re := by
  rw [real_inner_comm,osBoundaryProbeVector,osQuarticFormSlot,formInner hm]
  unfold osPointSource
  rw [Real.fourierIntegralInv_eq']
  apply congrArg Complex.re
  congr 1
  funext k
  change conj ((osTransferSymbol r k : ℂ) * conj (osPointWave x k)) *
    (osCovWeight m 0 k : ℂ) * 𝓕 p k = _
  rw [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  simp [osPointWave,stableFourierPhase,real_inner_smul_left,smul_eq_mul,osCovWeight,osTransferSymbol_zero]
  ring_nf

/-- Locality of the massive differential operator and disjoint supports force
the reflected zero block for any positive-time pair. -/
theorem OSPositiveTimeTest.reflectedBlock_zero (u : OSPositiveTimeTest) {m : ℝ} (hm : 0 < m)
    (q : OSProbe) (hq : tsupport q ⊆ {x | 0 < x 0}) :
    osReflectedBlock m 0 (osMassiveLocal m u.probe) q = 0 := by
  rw [osReflectedBlock_local hm]
  have hF (k : OSFourSpace) : conj (𝓕 u.probe (osTimeReflect k)) =
      𝓕⁻ (osReflectProbe u.probe) k := by
    rw [←osReflectProbe_fourier]
    exact (osFourier_inverse_real (fun x => u.value (osTimeReflect x)) k).symm
  simp only [osTransferSymbol_zero,Complex.ofReal_one,one_mul,hF]
  rw [osFourier_duality _ q.integrable]
  have hz (x : OSFourSpace) : osReflectProbe u.probe x * q x = 0 := by
    by_cases hx : 0 < x 0
    · apply mul_eq_zero_of_left
      apply image_eq_zero_of_notMem_tsupport (f := u.probe)
      intro hy
      have h := u.probe_support hy
      change 0 < osTimeReflect x 0 at h
      rw [osTimeReflect_time] at h
      linarith
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hy => hx (hq hy)))
  simp only [hz,integral_zero]

def OSPositiveTimeTest.reflected (u : OSPositiveTimeTest) (x : OSFourSpace) : ℝ := u.value (osTimeReflect x)

private theorem OSPositiveTimeTest.reflected_cont (u : OSPositiveTimeTest) :
    Continuous u.reflected := u.smooth.continuous.comp osTimeReflect_continuous

private theorem OSPositiveTimeTest.reflected_compact (u : OSPositiveTimeTest) :
    HasCompactSupport u.reflected := u.compact.comp_homeomorph osTimeReflectionHomeomorph

private theorem OSPositiveTimeTest.reflected_nonzero (u : OSPositiveTimeTest) :
    ∃ x, 0 < u.reflected x := by
  obtain ⟨x,hx⟩ := u.nonzero
  exact ⟨osTimeReflect x,by simpa [reflected,osTimeReflect_involutive x] using hx⟩

def osIndependentTestProbe (m : ℝ) (u h : OSPositiveTimeTest) : OSBoundaryTest → OSProbe
  | .localProbe => osMassiveLocal m u.probe
  | .reflectedLocal => osReflectProbe (osMassiveLocal m u.probe)
  | .bump => h.probe
  | .reflectedBump => osReflectProbe h.probe

def osIndependentFormSlot {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest) :
    OSQuarticSlot → OSMassiveFormSpace
  | .inl i => osBoundaryProbeVector hm (osIndependentTestProbe m u h i)
  | .inr x => osQuarticFormSlot hm hr (.inr x)

theorem osIndependentProbe_null {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest) :
    let s := osIndependentFormSlot hm hr u h
    ⟪s (.inl .reflectedLocal),s (.inl .localProbe)⟫_ℝ = 0 ∧
    ⟪s (.inl .reflectedLocal),s (.inl .bump)⟫_ℝ = 0 ∧
    ⟪s (.inl .reflectedBump),s (.inl .localProbe)⟫_ℝ = 0 := by
  intro s
  simp only [s, osIndependentFormSlot, osIndependentTestProbe, osBoundaryProbeVector_reflected]
  rw [u.reflectedBlock_zero hm _ ((osMassiveLocal_tsupport m _).trans u.probe_support),
    u.reflectedBlock_zero hm _ h.probe_support,←osReflectedBlock_hermitian m 0 (osMassiveLocal m u.probe),
    u.reflectedBlock_zero hm _ h.probe_support]
  simp

/-- The four distinct contractions appearing on the right of the differentiated
Wick reflection form. Local slots cancel the massive inverse, while the other
slots retain the massive Green kernel. -/
def osIndependentTransfer (m r : ℝ) (u h : OSPositiveTimeTest) : OSBoundaryTest → OSFourSpace → ℝ
  | .localProbe => osPoissonTransfer r u.value
  | .reflectedLocal => osPoissonTransfer r u.reflected
  | .bump => osGreenPoissonTransfer m r h.value
  | .reflectedBump => osGreenPoissonTransfer m r h.reflected

theorem osIndependentProbe_point {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest)
    (i : OSBoundaryTest) (x : OSFourSpace) :
    let s := osIndependentFormSlot hm hr u h
    ⟪s (.inl i),s (.inr x)⟫_ℝ = osIndependentTransfer m r u h i x := by
  intro s
  change ⟪osBoundaryProbeVector hm _,osQuarticFormSlot hm hr (.inr x)⟫_ℝ = _
  rw [osBoundaryProbeVector_point]
  have hu := u.smooth.continuous
  have hh := h.smooth.continuous
  cases i with
  | localProbe =>
    exact congrArg Complex.re (congrFun (osPointSource_local_spatial hm hr u.probe hu
      (hu.integrable_of_hasCompactSupport u.compact) rfl) x)
  | reflectedLocal =>
    change (osPointSource m r (osReflectProbe (osMassiveLocal m u.probe)) x).re = _
    rw [←osMassiveLocal_reflect]
    exact congrArg Complex.re (congrFun (osPointSource_local_spatial hm hr (osReflectProbe u.probe)
      u.reflected_cont (u.reflected_cont.integrable_of_hasCompactSupport u.reflected_compact) rfl) x)
  | bump =>
    exact congrArg Complex.re (congrFun (osPointSource_spatial hm hr h.probe hh
      (hh.integrable_of_hasCompactSupport h.compact) rfl) x)
  | reflectedBump =>
    exact congrArg Complex.re (congrFun (osPointSource_spatial hm hr (osReflectProbe h.probe) h.reflected_cont
      (h.reflected_cont.integrable_of_hasCompactSupport h.reflected_compact) rfl) x)

theorem osIndependentTransfer_positive {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (u h : OSPositiveTimeTest)
    (i : OSBoundaryTest) :
    Continuous (osIndependentTransfer m r u h i) ∧ ∀ x, 0 < osIndependentTransfer m r u h i x := by
  have hu := u.smooth.continuous
  have hh := h.smooth.continuous
  cases i with
  | localProbe => exact ⟨osPoissonTransfer_continuous hr hu (hu.integrable_of_hasCompactSupport u.compact),
      osPoissonTransfer_pos hr hu u.compact u.nonneg u.nonzero⟩
  | reflectedLocal => exact ⟨osPoissonTransfer_continuous hr u.reflected_cont
      (u.reflected_cont.integrable_of_hasCompactSupport u.reflected_compact),
      osPoissonTransfer_pos hr u.reflected_cont u.reflected_compact (fun x => u.nonneg (osTimeReflect x)) u.reflected_nonzero⟩
  | bump => exact ⟨osGreenPoissonTransfer_continuous hm hr hh (hh.integrable_of_hasCompactSupport h.compact),
      osGreenPoissonTransfer_pos hm hr hh h.compact h.nonneg h.nonzero⟩
  | reflectedBump => exact ⟨osGreenPoissonTransfer_continuous hm hr h.reflected_cont
      (h.reflected_cont.integrable_of_hasCompactSupport h.reflected_compact),
      osGreenPoissonTransfer_pos hm hr h.reflected_cont h.reflected_compact (fun x => h.nonneg (osTimeReflect x)) h.reflected_nonzero⟩

/-- Exact transport of strict positive-time support by a sector chart, with the
sector's own oriented GT coordinate. No common time unit is substituted. -/
theorem SectorPlane.Plane.osIndependentProbe_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (diamond : SectorPlane.Plane E) (u : OSPositiveTimeTest) :
    tsupport (diamond.osChartProbe u.probe) ⊆ {x | 0 < diamond.orientedGT (x 0)} := by
  intro x hx
  have hx' : x ∈ closure (diamond.osOrientedChart.toHomeomorph ⁻¹' Function.support u.probe) := hx
  rw [←Homeomorph.preimage_closure] at hx'
  have ht := u.probe_support hx'
  change 0 < (diamond.osOrientedChart x) 0 at ht
  rwa [diamond.osOrientedChart_time] at ht

private theorem osStableCovariance_isometry {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (e : OSFourSpace ≃ₗᵢ[ℝ] OSFourSpace) (x : OSFourSpace) :
    stableCoordinateCovariance r m (e x) = stableCoordinateCovariance r m x := by
  apply Complex.ofReal_injective
  rw [←stableCoordinateCovariance_inverseFourier hr hm,←stableCoordinateCovariance_inverseFourier hr hm]
  congr 1
  let f := fun q => stableFourierPhase q (e x) * (scalarCovariance r 0 m q : ℂ)
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with k
  simp [f,stableFourierPhase,scalarCovariance_stable]

private theorem osConvolution_chart (e : OSFourSpace ≃ₗᵢ[ℝ] OSFourSpace) (K g : OSFourSpace → ℝ)
    (he : ∀ x, K (e x) = K x) (x : OSFourSpace) :
    (∫ y, K (x-y) * g (e y)) = ∫ y, K (e x-y) * g y := by
  rw [←e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (fun y => K (e x-y)*g y)]
  simp only [←map_sub,he]

/-- The local and massive Poisson factors transport with the locked sector chart.
In particular, the reflected factors use the very same reflection, which
commutes with that chart. -/
theorem SectorPlane.Plane.osQuarticTransfer_chart {E : Type*} [Norm E] (diamond : SectorPlane.Plane E)
    {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (g : OSFourSpace → ℝ) (x : OSFourSpace) :
    osPoissonTransfer r (g ∘ diamond.osOrientedChart) x = osPoissonTransfer r g (diamond.osOrientedChart x) ∧
    osGreenPoissonTransfer m r (g ∘ diamond.osOrientedChart) x =
      osGreenPoissonTransfer m r g (diamond.osOrientedChart x) := by
  exact ⟨osConvolution_chart _ _ _ (fun y => by simp [stablePoissonKernel,stablePoissonRadius]) _,
    osConvolution_chart _ _ _ (osStableCovariance_isometry hm hr _) _⟩

end UV
