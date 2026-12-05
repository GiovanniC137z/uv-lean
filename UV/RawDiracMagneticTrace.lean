import UV.RawDiracMagneticSquare
import UV.RawDiracProperTime

/-! A single charged four-spinor in a constant magnetic plane. The
components of its squared differential have scalar magnetic heat kernels
with the two opposite curvature shifts, twice each. Trace both operators
on the same measurable region of finite positive volume. -/
noncomputable section
namespace UV.RawDirac
open UV.RootMagnetic UV.RootMagneticLandauTransform UV.RootMagneticHeatRows
open UV.RootMagneticLocalTrace UV.RootMagneticFreeGraph UV.RootMagneticFreeTrace
open UV.RootMagneticActualResponse UV.RootMagneticSourceIdentification
open MeasureTheory Set Filter Real
open scoped Topology ENNReal InnerProductSpace Interval

open UV.RootMagneticHeatSemigroup UV.RootMagneticHeatGenerator UV.RootMagneticSpatialGraph

private theorem weighted_slope (s : ℝ) (F : ℝ → SpatialCarrier) (f g : SpatialCarrier)
    (h : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (F t - f)) (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((exp (-t*s) : ℂ) • F t - f))
      (𝓝[>] 0) (𝓝 (g - (s : ℂ) • f)) := by
  have hd : HasDerivAt (fun t : ℝ => (exp (-t*s) : ℂ)) (-(s : ℂ)) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg.mul_const (s : ℂ)).cexp
  have hv : Tendsto (fun t : ℝ => (exp (-t*s) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * ((exp (-t*s) : ℂ) - 1))
      (𝓝[>] 0) (𝓝 (-(s : ℂ))) := by
    simpa only [zero_add, neg_zero, zero_mul, exp_zero, Complex.ofReal_one,
      Complex.real_smul, Complex.ofReal_inv] using hd.tendsto_slope_zero_right
  have hr := (hv.smul h).add (hq.smul (tendsto_const_nhds (x := f)))
  rw [one_smul, neg_smul, ← sub_eq_add_neg] at hr
  refine hr.congr fun t => ?_
  dsimp only
  simp only [smul_sub, smul_smul]
  module

/-- The maximal right-generator graph of each weighted Landau heat block
is the scalar magnetic graph translated by that spin component's shift. -/
theorem spin_block_generator_iff {b : ℝ} (hb : b ≠ 0) (m : ℝ) (k : Fin 4)
    (f g : SpatialCarrier) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((exp (-t*shift b k) : ℂ) •
      spatialHeat hb m (positiveTime t) f - f)) (𝓝[>] 0) (𝓝 (-g)) ↔
      (f, g - (shift b k : ℂ) • f) ∈ (spatialSpectralOperator hb m).graph := by
  let s := shift b k
  constructor
  · intro h
    have hu := weighted_slope (-s)
      (fun t : ℝ => (exp (-t*s) : ℂ) • spatialHeat hb m (positiveTime t) f) f (-g) h
    apply (spatialHeat_generator_iff hb m f _).mp
    convert hu.congr (fun t => ?_) using 1
    · dsimp only [s]; congr 1; simp only [Complex.ofReal_neg, neg_smul]; abel
    · dsimp only; rw [smul_smul, ← Complex.ofReal_mul, ← exp_add]
      simp
  · intro h
    have hu := weighted_slope s (fun t : ℝ => spatialHeat hb m (positiveTime t) f)
      f _ ((spatialHeat_generator_iff hb m f _).mpr h)
    convert hu using 1
    dsimp only [s]; congr 1; abel

/-- The same right generator, expressed directly with the closure of
the actual scalar magnetic differential graph on spatial functions. -/
theorem spin_block_literal_graph {b : ℝ} (hb : b ≠ 0) (m : ℝ) (k : Fin 4)
    (f g : SpatialCarrier) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • ((exp (-t*shift b k) : ℂ) •
      spatialHeat hb m (positiveTime t) f - f)) (𝓝[>] 0) (𝓝 (-g)) ↔
      (f, g - (shift b k : ℂ) • f) ∈
        (UV.RootMagneticDifferentialClosure.literalDifferentialGraph hb m).topologicalClosure := by
  rw [spin_block_generator_iff, UV.RootMagneticDifferentialClosure.literal_magnetic_graph_closure]

/-- The pointwise squared Dirac action in precisely the measure-preserving
coordinate chart used for the scalar magnetic heat operator. -/
theorem adjoint_square_chart (b m : ℝ) (f : Spinor) (k : Fin 4) (x : FourSpace) :
    diracAdjoint b m (dirac b m f) k x =
      UV.RootMagneticDifferentialAction.magneticDifferential b m (fun p => f k (fourCoordinates.symm p))
        (fourCoordinates x) + (shift b k : ℂ) * f k x := by
  rw [adjoint_square, magneticDifferential_schwartz_chart]
  rfl

/-- Restricting each weighted heat block to the same region before taking
its trace agrees with weighting the localized scalar heat operator. -/
theorem spin_block_localization {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t)
    (m : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (k : Fin 4) (f : SpatialCarrier) :
    let P := localProjection spatialMeasure S hS
    P ((exp (-t*shift b k) : ℂ) • spatialHeat hb m ⟨t, ht.le⟩ (P f)) =
      (exp (-t*shift b k) : ℂ) • localizedHeat hb ht m S hS f := by
  dsimp only
  rw [map_smul]
  rfl

/-- The localized diagonal trace of one of the four shifted scalar blocks. -/
def magneticSpinTrace {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (m : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : ℝ :=
  ∑ k : Fin 4, ∑' j, (⟪(Real.exp (-t * shift b k) : ℂ) •
    localizedHeat hb ht m S hS (spatialBasis j), spatialBasis j⟫_ℂ).re

theorem magneticSpinTrace_value {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (m : ℝ)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) :
    magneticSpinTrace hb ht m S hS = spatialMeasure.real S * scalarHeatDensity b m t *
      (4*cosh (b*t)) := by
  have hs := magneticScalarTrace_value hb ht m S hS hfin
  unfold magneticScalarTrace at hs
  simp only [magneticSpinTrace, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    tsum_mul_left, hs]
  simp [Fin.sum_univ_four, shift, cosh_eq, mul_comm t b, neg_mul]
  ring

private theorem scalarDiagonal_value {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) :
    UV.ContinueNormalHolonomy.scalarMagneticDiagonal b t =
      (b*t/sinh (b*t))/(4*π*t)^2 := by
  have hx := mul_pos (abs_pos.mpr hb) ht
  have hsum := (eq_div_iff (by positivity : 2*(|b| *t) ≠ 0)).mpr (by
    simpa only [mul_comm (2*(|b| *t))] using landau_level_sum hx)
  have he : b*t / sinh (b*t) = |b| *t / sinh (|b| *t) := by
    rcases lt_or_gt_of_ne hb with h | h
    · simp [abs_of_neg h]
    · rw [abs_of_pos h]
  rw [he, UV.ContinueNormalHolonomy.scalarMagneticDiagonal_landau hb ht, hsum]
  field_simp [ht.ne', abs_ne_zero.mpr hb, pi_ne_zero, sinh_ne_zero.mpr hx.ne']
  ring

/-- Relative local heat trace per common spatial volume. The free spinor
has four identical scalar components. -/
def relativeHeat (b m t : ℝ) (S : Set (ℝ × Transverse)) (hS : MeasurableSet S) : ℝ :=
  if ht : 0 < t then
    let F := ∑ _ : Fin 4, freeScalarTrace ht m (fourCoordinates ⁻¹' S)
      (hS.preimage fourCoordinates.measurable)
    if hb : b = 0 then (F-F)/spatialMeasure.real S
    else (magneticSpinTrace hb ht m S hS - F)/spatialMeasure.real S
  else 0

theorem relativeHeat_value (b m : ℝ) {t : ℝ} (ht : 0 < t) (S : Set (ℝ × Transverse))
    (hS : MeasurableSet S) (hfin : spatialMeasure S ≠ ∞) (hvol : spatialMeasure.real S ≠ 0) :
    relativeHeat b m t S hS = 4 * exp (-t*m^2) / (4*π*t)^2 * bracket (b*t) := by
  rw [relativeHeat, dif_pos ht]
  by_cases hb : b = 0
  · simp [hb, bracket]
  simp only [dif_neg hb, magneticSpinTrace_value hb ht m S hS hfin]
  have hm := fourCoordinates_measure_preimage S hS
  have hreal : (volume : Measure FourSpace).real (fourCoordinates ⁻¹' S) = spatialMeasure.real S := by
    simp only [Measure.real, hm]
  rw [freeScalarTrace_value ht m _ _ (by rwa [hm]), hreal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [scalarHeatDensity, scalarDiagonal_value hb ht, freeHeatDensity, bracket, if_neg (mul_ne_zero hb ht.ne')]
  field_simp [hvol, pi_ne_zero, ht.ne', sinh_ne_zero.mpr (mul_ne_zero hb ht.ne')]

/-- eq:uvpeA-dirac-heat, with the one-half relative determinant heat
trace in a common local volume and a common proper-time interval. -/
theorem dirac_heat (e B m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ ≤ T)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) (hvol : spatialMeasure.real S ≠ 0) :
    (∫ t in δ..T, relativeHeat (e*B) m t S hS / (2*t)) = action m δ T (e*B) := by
  rw [intervalIntegral.integral_of_le hT, action, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [relativeHeat_value _ _ (hδ.trans ht.1) S hS hfin hvol]
  ring

/-- eq:uvpeA-raw-log for the original local one-spinor trace itself. -/
theorem dirac_heat_raw_log (e m : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : δ < T)
    (S : Set (ℝ × Transverse)) (hS : MeasurableSet S)
    (hfin : spatialMeasure S ≠ ∞) (hvol : spatialMeasure.real S ≠ 0) :
    Tendsto (fun B => (∫ t in δ..T, relativeHeat (e*B) m t S hS / (2*t)) / B^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (e^2/(24*π^2) * ∫ t in δ..T, exp (-t*m^2)/t)) := by
  simpa only [dirac_heat e _ m hδ hT.le S hS hfin hvol] using raw_log e m hδ hT

end UV.RawDirac
