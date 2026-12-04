import UV.CompletionRootMagneticHeatRepresentation
import UV.ExpandedHilbertSchmidtPreparation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Local trace of the same spatial magnetic heat operator. The local
projection is actual multiplication by a measurable-set indicator on
spatial L². Parseval applied to the constructed half-time rows evaluates
its Hilbert--Schmidt columns; adjoint columns identify the diagonal
trace of the positive localized full-time heat operator.
-/

noncomputable section
open scoped NNReal
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Function
open scoped ENNReal InnerProductSpace ComplexConjugate
open UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatRows
open UV.RootMagneticHeatRepresentation

namespace UV.RootMagneticLocalTrace

section LocalProjection

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S)

private def cutLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := UV.sourceL2Cut μ S hS
  map_add' f g := by
    apply Lp.ext
    filter_upwards [UV.sourceL2Cut_coe μ S hS (f + g),
      UV.sourceL2Cut_coe μ S hS f, UV.sourceL2Cut_coe μ S hS g,
      Lp.coeFn_add f g, Lp.coeFn_add (UV.sourceL2Cut μ S hS f)
        (UV.sourceL2Cut μ S hS g)] with x hfg hf hg ha hs
    simp only [Pi.add_apply] at ha hs
    rw [hfg, hs, hf, hg]
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using ha
    · simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [UV.sourceL2Cut_coe μ S hS (c • f), UV.sourceL2Cut_coe μ S hS f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (UV.sourceL2Cut μ S hS f)] with x hcf hf ha hs
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at ha hs ⊢
    rw [hcf, hs, hf]
    by_cases hx : x ∈ S <;> simp [hx, ha]

private theorem cutLinear_norm (f : Lp ℂ 2 μ) : ‖cutLinear μ S hS f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [UV.sourceL2Cut_coe μ S hS f] with x hx
  change ‖UV.sourceL2Cut μ S hS f x‖ ≤ _
  rw [hx]
  by_cases hs : x ∈ S <;> simp [hs]

def localProjection : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (cutLinear μ S hS).mkContinuous 1
    (fun f => by simpa only [one_mul] using cutLinear_norm μ S hS f)

theorem localProjection_ae (f : Lp ℂ 2 μ) :
    ⇑(localProjection μ S hS f) =ᵐ[μ] S.indicator f := UV.sourceL2Cut_coe μ S hS f

theorem localProjection_adjoint :
    (localProjection μ S hS).adjoint = localProjection μ S hS := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localProjection_ae μ S hS f, localProjection_ae μ S hS g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ S <;> simp [hx]

theorem localProjection_square :
    (localProjection μ S hS).comp (localProjection μ S hS) = localProjection μ S hS := by
  ext1 f
  apply Lp.ext
  filter_upwards [localProjection_ae μ S hS (localProjection μ S hS f),
    localProjection_ae μ S hS f] with x hh hf
  change localProjection μ S hS (localProjection μ S hS f) x = localProjection μ S hS f x
  rw [hh, hf]
  by_cases hx : x ∈ S <;> simp [hx, hf]

private theorem l2_norm_square_lintegral (f : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [← UV.RootMagneticProductL2.integral_square_norm f]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Eventually.of_forall (fun _ => sq_nonneg _))

theorem localProjection_norm_square (f : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖localProjection μ S hS f‖ ^ 2) =
      ∫⁻ x in S, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [l2_norm_square_lintegral]
  rw [← lintegral_indicator hS _]
  apply lintegral_congr_ae
  filter_upwards [localProjection_ae μ S hS f] with x hx
  rw [hx]
  by_cases hs : x ∈ S <;> simp [hs]

end LocalProjection

abbrev spatialMeasure : Measure (ℝ × Transverse) :=
  (volume : Measure ℝ).prod (volume : Measure Transverse)

/-- Countability follows from actual separability of the spatial L²
space. Thus the local trace theorem does not assume an additional
countable-basis existence statement. -/
theorem spatialBasis_countable {ι : Type*} (B : HilbertBasis ι ℂ SpatialCarrier) : Countable ι := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hd : Pairwise (Disjoint on (fun i => Metric.ball (B i) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : dist (B i) (B j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ]
      rw [B.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one,
        B.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := B i) (y := B j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨B i, Metric.mem_ball_self (by norm_num)⟩)

private theorem basis_parseval {ι : Type*} (B : HilbertBasis ι ℂ SpatialCarrier)
    (f : SpatialCarrier) :
    (∑' i, ENNReal.ofReal (‖⟪f, B i⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (B.repr f)
  have hs : HasSum (fun i => ‖⟪f, B i⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr_apply_apply,
      LinearIsometryEquiv.norm_map, norm_inner_symm] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

def localizedHalf {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : SpatialCarrier →L[ℂ] SpatialCarrier :=
  (localProjection spatialMeasure S hS).comp (spatialHeat hb v (halfTime ht))

/-- The local Hilbert--Schmidt mass is exactly the volume times the
pointwise half-time row norm, with the full physical normalization. -/
theorem localizedHalf_square_columns {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ SpatialCarrier) {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    (∑' i, ENNReal.ofReal (‖localizedHalf hb ht v S hS (B i)‖ ^ 2)) =
      spatialMeasure S * ENNReal.ofReal (scalarHeatDensity b v t) := by
  change (∑' i, ENNReal.ofReal
    (‖localProjection spatialMeasure S hS (spatialHeat hb v (halfTime ht) (B i))‖ ^ 2)) = _
  simp_rw [localProjection_norm_square]
  rw [← lintegral_tsum (fun i =>
    (((Lp.aestronglyMeasurable (spatialHeat hb v (halfTime ht) (B i))).norm.aemeasurable.pow_const 2).ennreal_ofReal).mono_measure Measure.restrict_le_self)]
  have hAll : ∀ᵐ p ∂spatialMeasure, ∀ i,
      spatialHeat hb v (halfTime ht) (B i) p = ⟪spatialRow hb ht v p, B i⟫_ℂ :=
    ae_all_iff.mpr (fun i => spatialHeat_half_row_ae hb ht v (B i))
  calc
    _ = ∫⁻ _p in S, ENNReal.ofReal (scalarHeatDensity b v t) ∂spatialMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hAll] with p hp
      simp_rw [hp]
      rw [basis_parseval B, spatialRow_norm_square hb ht]
    _ = _ := by simp [mul_comm]

theorem localizedHalf_summable_columns {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ SpatialCarrier) {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun i => ‖localizedHalf hb ht v S hS (B i)‖ ^ 2) := by
  have htop : (∑' i, ENNReal.ofReal (‖localizedHalf hb ht v S hS (B i)‖ ^ 2)) ≠ ∞ := by
    rw [localizedHalf_square_columns B hb ht v S hS]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal htop).congr (fun i => ENNReal.toReal_ofReal (sq_nonneg _))

theorem localizedHalf_real_columns {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ SpatialCarrier) {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) :
    (∑' i, ‖localizedHalf hb ht v S hS (B i)‖ ^ 2) =
      spatialMeasure.real S * scalarHeatDensity b v t := by
  have hs := localizedHalf_summable_columns B hb ht v S hS hfin
  have he := localizedHalf_square_columns B hb ht v S hS
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at he
  have hD : 0 ≤ scalarHeatDensity b v t :=
    mul_nonneg (Real.exp_nonneg _) (UV.RootMagneticMomentumSplit.scalarMagneticDiagonal_nonneg hb ht)
  have h := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, Measure.real] using h

def localizedHeat {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (v : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : SpatialCarrier →L[ℂ] SpatialCarrier :=
  (localProjection spatialMeasure S hS).comp
    ((spatialHeat hb v ⟨t, ht.le⟩).comp (localProjection spatialMeasure S hS))

set_option maxHeartbeats 1000000 in
theorem localizedHeat_factor {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) :
    localizedHeat hb ht v S hS =
      (localizedHalf hb ht v S hS).comp (localizedHalf hb ht v S hS).adjoint := by
  have htime : halfTime ht + halfTime ht = (⟨t, ht.le⟩ : ℝ≥0) := by
    apply Subtype.ext
    change t / 2 + t / 2 = t
    ring
  rw [localizedHalf, ContinuousLinearMap.adjoint_comp, spatialHeat_adjoint, localProjection_adjoint]
  ext1 f
  change localProjection spatialMeasure S hS
    (spatialHeat hb v ⟨t, ht.le⟩ (localProjection spatialMeasure S hS f)) =
      localProjection spatialMeasure S hS
        (spatialHeat hb v (halfTime ht)
          (spatialHeat hb v (halfTime ht) (localProjection spatialMeasure S hS f)))
  rw [← htime, spatialHeat_add]
  rfl

/-- Literal local heat trace of the closed magnetic spatial operator.
Every countable Hilbert basis gives the same trace, equal to local volume
times exp(-t v²) (4πt)⁻² (bt/sinh(bt)). -/
theorem magnetic_local_heat_trace {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ SpatialCarrier) {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun i => (⟪localizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) ∧
      (∑' i, (⟪localizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) =
        spatialMeasure.real S * scalarHeatDensity b v t := by
  let A := localizedHalf hb ht v S hS
  have hs := localizedHalf_summable_columns B hb ht v S hS hfin
  have hdiag (i : ι) : (⟪localizedHeat hb ht v S hS (B i), B i⟫_ℂ).re =
      ‖A.adjoint (B i)‖ ^ 2 := by
    rw [localizedHeat_factor]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left A.adjoint (B i)).symm
  have hs' := (UV.ExpandedHilbertSchmidt.adjoint_columns_bound B B A hs).1
  constructor
  · simpa only [hdiag] using hs'
  · simp_rw [hdiag]
    rw [UV.ExpandedHilbertSchmidt.adjoint_columns_eq B B A hs]
    exact localizedHalf_real_columns B hb ht v S hS hfin

theorem magnetic_local_heat_trace_all_bases {ι : Type*}
    (B : HilbertBasis ι ℂ SpatialCarrier) {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun i => (⟪localizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) ∧
      (∑' i, (⟪localizedHeat hb ht v S hS (B i), B i⟫_ℂ).re) =
        spatialMeasure.real S * scalarHeatDensity b v t := by
  letI : Countable ι := spatialBasis_countable B
  exact magnetic_local_heat_trace B hb ht v S hS hfin

/-- The basis is selected from the general Hilbert-space existence
theorem, with its countability proved above for this actual L² carrier. -/
def spatialBasisIndex : Type := ↥(Classical.choose (exists_hilbertBasis ℂ SpatialCarrier))

def spatialBasis : HilbertBasis spatialBasisIndex ℂ SpatialCarrier :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ SpatialCarrier))

instance spatialBasisIndex_countable : Countable spatialBasisIndex :=
  spatialBasis_countable spatialBasis

theorem canonical_magnetic_local_heat_trace {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (v : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) :
    Summable (fun i => (⟪localizedHeat hb ht v S hS (spatialBasis i), spatialBasis i⟫_ℂ).re) ∧
      (∑' i, (⟪localizedHeat hb ht v S hS (spatialBasis i), spatialBasis i⟫_ℂ).re) =
        spatialMeasure.real S * scalarHeatDensity b v t :=
  magnetic_local_heat_trace spatialBasis hb ht v S hS hfin

end UV.RootMagneticLocalTrace

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic local heat-trace audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticLocalTrace.localProjection_ae,
    `UV.RootMagneticLocalTrace.localProjection_adjoint,
    `UV.RootMagneticLocalTrace.localProjection_square,
    `UV.RootMagneticLocalTrace.localProjection_norm_square,
    `UV.RootMagneticLocalTrace.spatialBasis_countable,
    `UV.RootMagneticLocalTrace.localizedHalf_square_columns,
    `UV.RootMagneticLocalTrace.localizedHalf_summable_columns,
    `UV.RootMagneticLocalTrace.localizedHalf_real_columns,
    `UV.RootMagneticLocalTrace.localizedHeat_factor,
    `UV.RootMagneticLocalTrace.magnetic_local_heat_trace,
    `UV.RootMagneticLocalTrace.magnetic_local_heat_trace_all_bases,
    `UV.RootMagneticLocalTrace.canonical_magnetic_local_heat_trace
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic local heat-trace theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticLocalTrace).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticLocalTrace"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic local heat-trace axiom {name}"
  Lean.logInfo m!"Magnetic local heat-trace public roots: {roots.size}"
  Lean.logInfo m!"Magnetic local heat-trace compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic local heat-trace transitive axioms: {state.axioms.toList}"
