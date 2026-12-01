import UV.NeutralTipMaxwellCharge
import UV.WilsonPhotonProcess
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The equal-time Wilson factor of the neutral-tip insertion on its
three-dimensional reciprocal lattice. A single real Gaussian process
acts on the complex Fourier modes, viewed as a real Hilbert space. -/
noncomputable section
namespace UV.NeutralTipMaxwell
open MeasureTheory Filter Set Real UV.SectorPlane UV.WilsonCharge
open scoped Topology ENNReal RealInnerProductSpace

abbrev ChordSlot := Ioi (0:ℝ) × Spatial × Spatial
abbrev SpatialFiber := EuclideanSpace ℂ (Fin 3)
abbrev MaxwellModes := ℓ²(OrderedHopWinding,SpatialFiber)

private def complexSpatial (x : Spatial) : SpatialFiber :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

private theorem complexSpatial_sq (x : Spatial) : ‖complexSpatial x‖^2=‖x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,complexSpatial,PiLp.toLp_apply,Complex.norm_real]

/-- The slot consists of the depth, chord origin and lifted displacement.
The projector acts on the displacement before complexification. -/
def chordMode (δ : Fin 3→ℝ) (V : ℝ) (t : ChordSlot) (k : OrderedHopWinding) : SpatialFiber :=
  let p := orderedTorusMomentum δ k
  let phase := Complex.exp ((⟪p,t.2.1⟫:ℂ)*Complex.I)
  ((sqrt (weight δ t.1 k/(2*V)):ℂ)*phase*segment ⟪p,t.2.2⟫) • complexSpatial (transverse p t.2.2)

private theorem mode_square {V : ℝ} (hv : 0<V) (δ : Fin 3→ℝ) (t : ChordSlot) (k : OrderedHopWinding) :
    ‖chordMode δ V t k‖^2=transverseTerm δ t.1 t.2.2 k/(2*V) := by
  simp only [chordMode,norm_smul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (div_nonneg (weight_nonneg δ (t.1:ℝ) k) (show 0≤2*V by positivity)),
    complexSpatial_sq,transverseTerm]
  ring

private theorem chord_square_summable {V d : ℝ} {δ : Fin 3→ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hv : 0<V) (t : ChordSlot) : Summable (fun k => ‖chordMode δ V t k‖^2) := by
  simp_rw [mode_square hv]
  exact (torus_projection_identity hd hδ t.1.2 hv t.2.2).2.1.div_const _

def chordFeature {V d : ℝ} {δ : Fin 3→ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hv : 0<V)
    (t : ChordSlot) : MaxwellModes :=
  ⟨chordMode δ V t,memℓp_gen (by simpa using chord_square_summable hd hδ hv t)⟩

theorem chord_feature_variance {V d : ℝ} {δ : Fin 3→ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hv : 0<V)
    (t : ChordSlot) : ‖chordFeature hd hδ hv t‖^2=variance δ V t.1 t.2.2 := by
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (chordFeature hd hδ hv t)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h]
  change (∑' k, ‖chordMode δ V t k‖^2)=_
  simp_rw [mode_square hv,div_eq_mul_inv,tsum_mul_right]
  rfl

private theorem mode_measurable (δ : Fin 3→ℝ) (V : ℝ) (k : OrderedHopWinding) :
    Measurable (fun t : ChordSlot => chordMode δ V t k) := by
  have seg : Continuous segment := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry]; fun_prop
  have proj : Continuous (fun t : ChordSlot => complexSpatial (transverse (orderedTorusMomentum δ k) t.2.2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    unfold transverse
    fun_prop
  by_cases hk : k=0
  · simp [chordMode,weight,hk]
  · simp only [chordMode,weight,if_neg hk]
    exact (by fun_prop : Continuous (fun t : ChordSlot =>
      (sqrt (exp (-(2*(t.1:ℝ)*‖orderedTorusMomentum δ k‖))/‖orderedTorusMomentum δ k‖/(2*V)):ℂ)*
      Complex.exp ((⟪orderedTorusMomentum δ k,t.2.1⟫:ℂ)*Complex.I)*segment ⟪orderedTorusMomentum δ k,t.2.2⟫)).measurable.smul proj.measurable

private theorem feature_strong {V d : ℝ} {δ : Fin 3→ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hv : 0<V) :
    StronglyMeasurable (chordFeature hd hδ hv) := by
  classical
  let f (S : Finset OrderedHopWinding) (t : ChordSlot) := ∑ k ∈ S,lp.single 2 k (chordMode δ V t k)
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset OrderedHopWinding)) (f:=f)
  · intro S
    have h := Finset.stronglyMeasurable_sum S fun k _ =>
      (lp.singleContinuousLinearMap ℂ (fun _ : OrderedHopWinding => SpatialFiber) 2 k).continuous.comp_stronglyMeasurable
      (mode_measurable δ V k).stronglyMeasurable
    convert h using 1
    funext t
    simp only [f,Finset.sum_apply,lp.singleContinuousLinearMap_apply]
  · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single ENNReal.ofNat_ne_top (chordFeature hd hδ hv t)

/-- Read out the real Gaussian field on the entire family of chord features. -/
theorem wilson_vacuum_for_features (F : ChordSlot→MaxwellModes) (mF : StronglyMeasurable F) :
    ∃ (μ : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance MaxwellModes).family ∧
      Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      (∀ t, Z t =ᵐ[μ] (fun u => u (F t))) ∧ ∀ t e,
      (∫ u,Complex.exp (((e*Z t u:ℝ):ℂ)*Complex.I) ∂μ) =
        (exp (-(e^2*‖F t‖^2)/2):ℂ) := by
  classical
  obtain ⟨μ,Z,prob,field,joint,eval⟩ := joint_gaussian_readout _ mF
  refine ⟨μ,Z,prob,field,joint,eval,?_⟩
  intro t e
  let v : Fin 1→MaxwellModes := fun _ => F t
  let a : Fin 1→ℝ := fun _ => e
  have mp := osPositiveGaussian_projection _ _ field v
  have me : Measurable (fun u : MaxwellModes→ℝ => u ∘ v) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let f := fun x : Fin 1→ℝ => Complex.exp (((a ⬝ᵥ x:ℝ):ℂ)*Complex.I)
  have idF : (∫ u,Complex.exp (((e*Z t u:ℝ):ℂ)*Complex.I) ∂μ) = ∫ u,f (u ∘ v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [eval t] with u hu
    simp [hu,f,dotProduct,v,a]
  rw [idF,←integral_map me.aemeasurable (by dsimp [f]; fun_prop),mp]
  have char := MarkedPhoton.projectionLaw_characteristic _ ((formCovariance MaxwellModes).pos v) a
  change (∫ x,f x ∂_) = _ at char
  refine char.trans ?_
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_one,formCovariance,v,a,real_inner_self_eq_norm_sq,
    Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  ring

/-- The same jointly measurable centered field works for every start,
lift, depth and electric charge. Its vacuum phase is exp(-e²W/2) with
the physical transverse mode sum, including both Fourier quadratures. -/
theorem spatial_wilson_vacuum {V d : ℝ} {δ : Fin 3→ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hv : 0<V) :
    ∃ (μ : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit (α:=fun _ => ℝ) μ (formCovariance MaxwellModes).family ∧
      Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      (∀ t, Z t =ᵐ[μ] (fun u => u (chordFeature hd hδ hv t))) ∧ ∀ t e,
      (∫ u,Complex.exp (((e*Z t u:ℝ):ℂ)*Complex.I) ∂μ) =
        (exp (-(e^2*variance δ V t.1 t.2.2)/2):ℂ) := by
  simpa only [chord_feature_variance hd hδ hv] using
    wilson_vacuum_for_features (chordFeature hd hδ hv) (feature_strong hd hδ hv)

end UV.NeutralTipMaxwell
