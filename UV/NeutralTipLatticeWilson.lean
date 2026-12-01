import UV.NeutralTipReciprocalCell
import UV.NeutralTipWilsonVacuum

/-! The equal-time Gaussian chord field with the true reciprocal lattice
of the physical spatial cell, including oblique cells. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open MeasureTheory Set Real Filter UV.SectorPlane UV.NeutralTipPair UV.WilsonCharge
open scoped ENNReal Topology RealInnerProductSpace
open private UV.NeutralTipMaxwell.complexSpatial UV.NeutralTipMaxwell.complexSpatial_sq from UV.NeutralTipWilsonVacuum

def latticeChordMode (A : ReciprocalCoordinates) (V : ℝ) (t : ChordSlot) (k : OrderedHopWinding) : SpatialFiber :=
  let p := latticeMomentum A k
  let phase := Complex.exp ((⟪p,t.2.1⟫:ℂ)*Complex.I)
  ((sqrt (latticeWeight A 1 t.1 k/(2*V)):ℂ)*phase*segment ⟪p,t.2.2⟫) • UV.NeutralTipMaxwell.complexSpatial (transverse p t.2.2)

private theorem lattice_chord_mode_square (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V)
    (t : ChordSlot) (k : OrderedHopWinding) :
    ‖latticeChordMode A V t k‖^2=latticeTransverseMode A t.1 t.2.2 k/(2*V) := by
  simp only [latticeChordMode,norm_smul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (div_nonneg (lattice_weight_nonneg A 1 (t.1:ℝ) k) (show 0≤2*V by positivity)),
    UV.NeutralTipMaxwell.complexSpatial_sq,latticeTransverseMode]
  ring

def latticeChordFeature (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) (t : ChordSlot) : MaxwellModes :=
  ⟨latticeChordMode A V t,memℓp_gen (by
    have s : Summable (latticeTransverseMode A t.1 t.2.2) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,cmp⟩ := lattice_variance_comparison A hV
      exact (cmp t.1.2 t.2.2).1
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,lattice_chord_mode_square A hV] using s.div_const (2*V))⟩

theorem lattice_chord_feature_variance (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) (t : ChordSlot) :
    ‖latticeChordFeature A hV t‖^2=latticeVariance A V t.1 t.2.2 := by
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (latticeChordFeature A hV t)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h]
  change (∑' k,‖latticeChordMode A V t k‖^2)=_
  simp_rw [lattice_chord_mode_square A hV,div_eq_mul_inv,tsum_mul_right]
  rfl

private theorem mode_measurable_lattice (A : ReciprocalCoordinates) (V : ℝ) (k : OrderedHopWinding) :
    Measurable (fun t : ChordSlot => latticeChordMode A V t k) := by
  have seg : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  have proj : Continuous (fun t : ChordSlot => UV.NeutralTipMaxwell.complexSpatial (transverse (latticeMomentum A k) t.2.2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    unfold transverse
    fun_prop
  by_cases hk : k=0
  · simp [latticeChordMode,latticeWeight,hk]
  · simp only [latticeChordMode,latticeWeight,if_neg hk,pow_one]
    exact (by fun_prop : Continuous (fun t : ChordSlot =>
      (sqrt (exp (-(2*(t.1:ℝ)*‖latticeMomentum A k‖))/‖latticeMomentum A k‖/(2*V)):ℂ)*
      Complex.exp ((⟪latticeMomentum A k,t.2.1⟫:ℂ)*Complex.I)*segment ⟪latticeMomentum A k,t.2.2⟫)).measurable.smul proj.measurable

private theorem lattice_feature_strong (A : ReciprocalCoordinates) {V : ℝ} (hV : 0<V) :
    StronglyMeasurable (latticeChordFeature A hV) := by
  let f (S : Finset OrderedHopWinding) (t : ChordSlot) := ∑ k ∈ S,lp.single 2 k (latticeChordMode A V t k)
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset OrderedHopWinding)) (f:=f)
  · intro S
    have h := Finset.stronglyMeasurable_sum S fun k _ =>
      (lp.singleContinuousLinearMap ℂ (fun _ : OrderedHopWinding => SpatialFiber) 2 k).continuous.comp_stronglyMeasurable
      (mode_measurable_lattice A V k).stronglyMeasurable
    convert h using 1
    funext t
    simp only [f,Finset.sum_apply,lp.singleContinuousLinearMap_apply]
  · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single ENNReal.ofNat_ne_top (latticeChordFeature A hV t)

theorem cell_wilson_vacuum (b : CellBasis) :
    let A := reciprocalCell b
    let V := boxVolume b
    ∃ (μ : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance MaxwellModes).family ∧
      Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      (∀ t, Z t =ᵐ[μ] fun u => u (latticeChordFeature A (box_volume_pos b) t)) ∧ ∀ t e,
      (∫ u,Complex.exp (((e*Z t u:ℝ):ℂ)*Complex.I) ∂μ) =
        (exp (-(e^2*latticeVariance A V t.1 t.2.2)/2):ℂ) := by
  intro A V
  simpa only [lattice_chord_feature_variance A (box_volume_pos b)] using
    wilson_vacuum_for_features _ (lattice_feature_strong A (box_volume_pos b))

end UV.NeutralTipMaxwell
