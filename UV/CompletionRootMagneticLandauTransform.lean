import UV.CompletionRootMagneticProductL2
import UV.CompletionRootMagneticPhysicalFourier
import UV.ContinueGaugeRootDiagonal
import Mathlib.MeasureTheory.Group.Prod

/-! The actual spatial Landau transform. This composes the constructed
partial physical Fourier unitary, the measure-preserving oscillator-centre
shift, and the onto Hermite expansion on continuum momentum fibres.

The domain is the literal four-coordinate product `ℝ × EuclideanSpace ℝ
(Fin 3)` with product Lebesgue measure. The target is scalar L² of
`ℕ × EuclideanSpace ℝ (Fin 3)` with `count × dk/(2π)^3`. The coefficient
formula uses the existing normalized real Hermite functions. Identifying
the transported spatial differential graph and its heat diagonal remains
a separate step; no such identification is assumed here.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped InnerProductSpace ComplexConjugate
open UV.RootMagneticProductL2 UV.RootMagneticPhysicalFourier

namespace UV.RootMagneticLandauTransform

private def countUnitary : UV.OpeningFock ≃ₗᵢ[ℂ] UV.RootMagnetic.LandauCountL2 :=
  Classical.choose UV.RootMagnetic.number_count_unitary

private theorem countUnitary_apply (f : UV.OpeningFock) (n : ℕ) : countUnitary f n = f n :=
  Classical.choose_spec UV.RootMagnetic.number_count_unitary f n

def countBasis : HilbertBasis ℕ ℂ UV.RootMagnetic.LandauCountL2 :=
  HilbertBasis.ofRepr countUnitary.symm

theorem countBasis_apply (n m : ℕ) : countBasis n m = if m = n then 1 else 0 := by
  have he : countBasis n = countUnitary (lp.single 2 n (1 : ℂ)) := by
    rw [← countBasis.repr_symm_single]
    rfl
  rw [he, countUnitary_apply]
  by_cases hm : m = n
  · subst m
    simp
  · rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) hm, if_neg hm]

def landauBasis {b : ℝ} (hb : 0 < b) :
    HilbertBasis ℕ ℂ UV.RootMagnetic.LebesgueFiber :=
  Classical.choose (UV.RootMagnetic.root_landau_basis hb)

theorem landauBasis_ae {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ⇑(landauBasis hb n) =ᵐ[volume] UV.RootMagnetic.normalizedLandauMode b n :=
  Classical.choose_spec (UV.RootMagnetic.root_landau_basis hb) n

section Hermite

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]

def hermiteExpansion {b : ℝ} (hb : 0 < b) :
    ProductL2 (volume : Measure ℝ) ν ≃ₗᵢ[ℂ] ProductL2 (Measure.count : Measure ℕ) ν :=
  basisUnitary volume ν Measure.count (landauBasis hb) countBasis

omit [SFinite ν] in
private theorem count_coefficientRaw (F : ProductL2 (Measure.count : Measure ℕ) ν)
    (n : ℕ) (y : Y) : coefficientRaw Measure.count ν (countBasis n) F y = F (n, y) := by
  unfold coefficientRaw
  have he : (fun m : ℕ => conj (countBasis n m) * F (m, y)) =
      ({n} : Set ℕ).indicator (fun m => F (m, y)) := by
    funext m
    by_cases hm : m = n <;> simp [countBasis_apply, hm]
  rw [he, integral_indicator (measurableSet_singleton n), integral_singleton]
  simp [Measure.real]

omit [SFinite ν] in
private theorem landau_coefficientRaw {b : ℝ} (hb : 0 < b)
    (F : ProductL2 (volume : Measure ℝ) ν) (n : ℕ) (y : Y) :
    coefficientRaw volume ν (landauBasis hb n) F y =
      ∫ x, UV.RootMagnetic.normalizedLandauMode b n x * F (x, y) := by
  apply integral_congr_ae
  filter_upwards [landauBasis_ae hb n] with x hx
  rw [hx]
  simp only [UV.RootMagnetic.normalizedLandauMode, Complex.conj_ofReal]

/-- The onto transform has the actual Hermite integral as every continuum
coefficient, almost everywhere in the momentum variable. -/
theorem hermiteExpansion_ae {b : ℝ} (hb : 0 < b)
    (F : ProductL2 (volume : Measure ℝ) ν) (n : ℕ) :
    (fun y => hermiteExpansion ν hb F (n, y)) =ᵐ[ν]
      fun y => ∫ x, UV.RootMagnetic.normalizedLandauMode b n x * F (x, y) := by
  have hCoeff := basisUnitary_coefficient volume ν Measure.count
    (landauBasis hb) countBasis F n
  filter_upwards [coefficient_ae Measure.count ν (countBasis n) (hermiteExpansion ν hb F),
    coefficient_ae volume ν (landauBasis hb n) F] with y hy hSource
  have hTarget : coefficient volume ν (landauBasis hb n) F y =
      hermiteExpansion ν hb F (n, y) := by
    rw [← hCoeff]
    exact hy.trans (count_coefficientRaw ν _ n y)
  exact hTarget.symm.trans (hSource.trans (landau_coefficientRaw ν hb F n y))

theorem hermiteExpansion_pureTensor {b : ℝ} (hb : 0 < b)
    (n : ℕ) (v : Lp ℂ 2 ν) :
    hermiteExpansion ν hb (pureTensor volume ν (landauBasis hb n) v) =
      pureTensor Measure.count ν (countBasis n) v :=
  basisUnitary_pureTensor volume ν Measure.count (landauBasis hb) countBasis n v

end Hermite

section CentreShift

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
  (σ : Y → ℝ) (hσ : Measurable σ)

def centreCoordinates : ℝ × Y ≃ᵐ ℝ × Y where
  toFun p := (p.1 - σ p.2, p.2)
  invFun p := (p.1 + σ p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.sub (hσ.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hσ.comp measurable_snd)).prodMk measurable_snd

theorem centreCoordinates_measurePreserving :
    MeasurePreserving (centreCoordinates σ hσ)
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hSkew : MeasurePreserving (fun p : Y × ℝ => (p.1, p.2 - σ p.1))
      (ν.prod volume) (ν.prod volume) := by
    apply (MeasurePreserving.id ν).skew_product (g := fun y z => z - σ y)
    · exact measurable_snd.sub (hσ.comp measurable_fst)
    · filter_upwards with y
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-σ y)).map_eq
  have hSwap : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod ν) (ν.prod volume) :=
    measurePreserving_swap
  have hSwapBack : MeasurePreserving Prod.swap (ν.prod volume) ((volume : Measure ℝ).prod ν) :=
    measurePreserving_swap
  exact hSwapBack.comp (hSkew.comp hSwap)

private def coordinateLpEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} {τ : Measure B} (e : A ≃ᵐ B) (he : MeasurePreserving e ρ τ) :
    Lp ℂ 2 τ ≃ₗᵢ[ℂ] Lp ℂ 2 ρ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ e he
  invFun := Lp.compMeasurePreserving e.symm he.symm
  left_inv f := by
    apply Lp.ext
    have hPull := he.symm.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f he)
    exact (Lp.coeFn_compMeasurePreserving _ he.symm).trans
      (hPull.trans (by simp [Function.comp_def]))
  right_inv f := by
    apply Lp.ext
    have hPull := he.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f he.symm)
    exact (Lp.coeFn_compMeasurePreserving _ he).trans
      (hPull.trans (by simp [Function.comp_def]))

def centreShift : ProductL2 (volume : Measure ℝ) ν ≃ₗᵢ[ℂ] ProductL2 (volume : Measure ℝ) ν :=
  coordinateLpEquiv (centreCoordinates σ hσ) (centreCoordinates_measurePreserving ν σ hσ)

theorem centreShift_ae (F : ProductL2 (volume : Measure ℝ) ν) :
    ⇑(centreShift ν σ hσ F) =ᵐ[(volume : Measure ℝ).prod ν]
      fun p => F (p.1 - σ p.2, p.2) :=
  Lp.coeFn_compMeasurePreserving F (centreCoordinates_measurePreserving ν σ hσ)

theorem centreShift_symm_ae (F : ProductL2 (volume : Measure ℝ) ν) :
    ⇑((centreShift ν σ hσ).symm F) =ᵐ[(volume : Measure ℝ).prod ν]
      fun p => F (p.1 + σ p.2, p.2) :=
  Lp.coeFn_compMeasurePreserving F (centreCoordinates_measurePreserving ν σ hσ).symm

theorem centreShift_sections_ae (F : ProductL2 (volume : Measure ℝ) ν) :
    ∀ᵐ y ∂ν, (fun x => centreShift ν σ hσ F (x, y)) =ᵐ[volume]
      fun x => F (x - σ y, y) := by
  have hMeas : MeasurableSet {p : ℝ × Y |
      centreShift ν σ hσ F p = F (p.1 - σ p.2, p.2)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable F).measurable.comp (centreCoordinates σ hσ).measurable)
  exact (ae_ae_comm hMeas).mp (ae_ae_of_ae_prod (centreShift_ae ν σ hσ F))

end CentreShift

abbrev Transverse := EuclideanSpace ℝ (Fin 3)
abbrev SpatialCarrier := ProductL2 (volume : Measure ℝ) (volume : Measure Transverse)
abbrev PartialMomentumCarrier := ProductL2 (volume : Measure ℝ) (physicalMomentumMeasure Transverse)
abbrev LandauCarrier := ProductL2 (Measure.count : Measure ℕ) (physicalMomentumMeasure Transverse)

def partialPhysicalFourier {b : ℝ} (hb : b ≠ 0) :
    SpatialCarrier ≃ₗᵢ[ℂ] PartialMomentumCarrier :=
  rightUnitary volume volume (physicalMomentumMeasure Transverse)
    (landauBasis (abs_pos.mpr hb)) physicalFourier

theorem partialPhysicalFourier_pureTensor {b : ℝ} (hb : b ≠ 0)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure Transverse)) :
    partialPhysicalFourier hb (pureTensor volume volume u v) =
      pureTensor volume (physicalMomentumMeasure Transverse) u (physicalFourier v) :=
  rightUnitary_pureTensor volume volume (physicalMomentumMeasure Transverse)
    (landauBasis (abs_pos.mpr hb)) physicalFourier u v

/-- Literal integral action on the dense tensor core, with the physical
three-momentum measure and phase. -/
theorem partialPhysicalFourier_schwartz_tensor_ae {b : ℝ} (hb : b ≠ 0)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : 𝓢(Transverse, ℂ)) :
    ⇑(partialPhysicalFourier hb (pureTensor volume volume u (v.toLp 2 volume)))
      =ᵐ[(volume : Measure ℝ).prod (physicalMomentumMeasure Transverse)]
      fun p => u p.1 * physicalFourierIntegral v p.2 := by
  rw [partialPhysicalFourier_pureTensor]
  have hPull := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := physicalMomentumMeasure Transverse)).ae_eq_comp
      (physicalFourier_schwartz_ae v)
  filter_upwards [pureTensor_ae volume (physicalMomentumMeasure Transverse) u
    (physicalFourier (v.toLp 2 volume)), hPull] with p hp hv
  change physicalFourier (v.toLp 2 volume) p.2 = physicalFourierIntegral v p.2 at hv
  rw [hp, hv]

def landauTransform {b : ℝ} (hb : b ≠ 0) : SpatialCarrier ≃ₗᵢ[ℂ] LandauCarrier :=
  ((partialPhysicalFourier hb).trans
    (centreShift (physicalMomentumMeasure Transverse) (fun k : Transverse => k 0 / b)
      (by fun_prop))).trans
        (hermiteExpansion (physicalMomentumMeasure Transverse) (abs_pos.mpr hb))

/-- Every transformed Landau coefficient is the actual shifted Hermite
integral of the constructed partial physical Fourier transform. -/
theorem landauTransform_coefficient_ae {b : ℝ} (hb : b ≠ 0)
    (F : SpatialCarrier) (n : ℕ) :
    (fun k => landauTransform hb F (n, k)) =ᵐ[physicalMomentumMeasure Transverse]
      fun k => ∫ x, UV.RootMagnetic.normalizedLandauMode |b| n (x + k 0 / b) *
        partialPhysicalFourier hb F (x, k) := by
  let P := partialPhysicalFourier hb F
  let σ : Transverse → ℝ := fun k => k 0 / b
  have hσ : Measurable σ := by dsimp [σ]; fun_prop
  have hHermite := hermiteExpansion_ae (physicalMomentumMeasure Transverse)
    (abs_pos.mpr hb) (centreShift (physicalMomentumMeasure Transverse) σ hσ P) n
  have hCentre := centreShift_sections_ae (physicalMomentumMeasure Transverse) σ hσ P
  filter_upwards [hHermite, hCentre] with k hk hs
  change hermiteExpansion (physicalMomentumMeasure Transverse) (abs_pos.mpr hb)
    (centreShift (physicalMomentumMeasure Transverse) σ hσ P) (n, k) = _
  calc
    _ = ∫ x, UV.RootMagnetic.normalizedLandauMode |b| n x *
        centreShift (physicalMomentumMeasure Transverse) σ hσ P (x, k) := hk
    _ = ∫ x, UV.RootMagnetic.normalizedLandauMode |b| n x * P (x - σ k, k) := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [hx]
    _ = ∫ x, UV.RootMagnetic.normalizedLandauMode |b| n (x + σ k) * P (x, k) := by
      have ht := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun x => UV.RootMagnetic.normalizedLandauMode |b| n x * P (x - σ k, k)) (σ k)
      simpa only [add_sub_cancel_right] using ht.symm
    _ = _ := rfl

end UV.RootMagneticLandauTransform

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual spatial Landau-transform proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticLandauTransform.countBasis_apply,
    `UV.RootMagneticLandauTransform.landauBasis_ae,
    `UV.RootMagneticLandauTransform.hermiteExpansion_ae,
    `UV.RootMagneticLandauTransform.hermiteExpansion_pureTensor,
    `UV.RootMagneticLandauTransform.centreCoordinates_measurePreserving,
    `UV.RootMagneticLandauTransform.centreShift_ae,
    `UV.RootMagneticLandauTransform.centreShift_symm_ae,
    `UV.RootMagneticLandauTransform.centreShift_sections_ae,
    `UV.RootMagneticLandauTransform.partialPhysicalFourier_pureTensor,
    `UV.RootMagneticLandauTransform.partialPhysicalFourier_schwartz_tensor_ae,
    `UV.RootMagneticLandauTransform.landauTransform_coefficient_ae
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual spatial Landau-transform theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticLandauTransform).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticLandauTransform"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual spatial Landau-transform axiom {name}"
  Lean.logInfo m!"Actual spatial Landau-transform public roots: {roots.size}"
  Lean.logInfo m!"Actual spatial Landau-transform compiled declarations: {names.length}"
  Lean.logInfo m!"Actual spatial Landau-transform transitive axioms: {state.axioms.toList}"
