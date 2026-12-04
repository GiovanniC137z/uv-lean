import UV.CompletionRootMagneticHeatSemigroup
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The right generator of the actual magnetic heat semigroup on the
maximal differential graph. The derivative is an L² norm limit, proved
by dominated convergence with the square-integrable multiplier image
as dominator. This connects the semigroup to the same closed spatial
differential operator, rather than only to a similarly named energy.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace ComplexConjugate
open UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticHeatSemigroup

namespace UV.RootMagneticHeatGenerator

def positiveTime (t : ℝ) : ℝ≥0 := ⟨max t 0, le_max_right _ _⟩

private theorem real_heat_quotient_bound {E t : ℝ} (hE : 0 ≤ E) (ht : 0 < t) :
    0 ≤ t⁻¹ * (Real.exp (-t * E) - 1) + E ∧
      t⁻¹ * (Real.exp (-t * E) - 1) + E ≤ E := by
  have hlow := Real.add_one_le_exp (-t * E)
  have hupp : Real.exp (-t * E) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hi : 0 < t⁻¹ := inv_pos.mpr ht
  constructor
  · have hq : -E ≤ t⁻¹ * (Real.exp (-t * E) - 1) := by
      calc
        -E = t⁻¹ * (-t * E) := by field_simp [ht.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hi.le
    linarith
  · exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr hupp))

section Spectral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem pointwise_heat_quotient_limit (E : ℝ) (a : ℂ) :
    Tendsto (fun t : ℝ =>
      ((t : ℂ)⁻¹ * ((Real.exp (-max t 0 * E) : ℂ) - 1)) * a)
      (𝓝[>] 0) (𝓝 (-(E : ℂ) * a)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * E)) (-E) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).neg.mul_const E).exp) using 1
    simp
  have hq := hd.tendsto_slope_zero_right
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul] at hq
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hq).mul
    (tendsto_const_nhds (x := a))
  rw [Complex.ofReal_neg] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [max_eq_left ht.le]
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]

private theorem quotient_ae (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (f : Lp ℂ 2 μ) (t : ℝ) :
    ⇑((t : ℂ)⁻¹ • (spectralHeat μ E hE hpos (positiveTime t) f - f)) =ᵐ[μ]
      fun x => (((t : ℂ)⁻¹ * ((Real.exp (-max t 0 * E x) : ℂ) - 1)) * f x) := by
  filter_upwards [Lp.coeFn_smul (t : ℂ)⁻¹
    (spectralHeat μ E hE hpos (positiveTime t) f - f),
    Lp.coeFn_sub (spectralHeat μ E hE hpos (positiveTime t) f) f,
    spectralHeat_ae μ E hE hpos (positiveTime t) f] with x hs hd hh
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hs hd
  rw [hs, hd, hh]
  dsimp [positiveTime]
  ring

/-- Every vector in the maximal real multiplier domain has the correct
right derivative in the L² norm. The proof uses the actual multiplier
image, so it also handles unbounded energies. -/
theorem spectralHeat_generator (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x)
    (f : (UV.sourceL2Multiplier μ (fun x => (E x : ℂ))).domain) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (spectralHeat μ E hE hpos (positiveTime t) f.val - f.val))
      (𝓝[>] 0) (𝓝 (-UV.sourceL2Multiplier μ (fun x => (E x : ℂ)) f)) := by
  let g := UV.sourceL2Multiplier μ (fun x => (E x : ℂ)) f
  have hg : ⇑g =ᵐ[μ] fun x => (E x : ℂ) * f.val x :=
    UV.sourceL2Multiplier_coe μ _ f
  let F : ℝ → X → ℂ := fun t x =>
    (((t : ℂ)⁻¹ * ((Real.exp (-max t 0 * E x) : ℂ) - 1)) * f.val x)
  let G : X → ℂ := fun x => -(E x : ℂ) * f.val x
  have hF (t : ℝ) :
      ⇑((t : ℂ)⁻¹ • (spectralHeat μ E hE hpos (positiveTime t) f.val - f.val)) =ᵐ[μ] F t := by
    exact quotient_ae μ E hE hpos f.val t
  have hG : ⇑(-g) =ᵐ[μ] G := by
    filter_upwards [Lp.coeFn_neg g, hg] with x hn hx
    simp only [Pi.neg_apply] at hn
    rw [hn, hx]
    simp only [G, neg_mul]
  apply l2_tendsto_of_dominated_square μ _ (-g) F G hF hG
    (fun x => ‖g x‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
  · filter_upwards with t
    dsimp [F, G]
    fun_prop
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    filter_upwards [hg] with x hx
    have hb := real_heat_quotient_bound (hpos x) ht
    have he : F t x - G x =
        ((t⁻¹ * (Real.exp (-t * E x) - 1) + E x : ℝ) : ℂ) * f.val x := by
      dsimp [F, G]
      rw [max_eq_left ht.le]
      push_cast
      ring
    rw [he, hx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hb.1, Real.norm_of_nonneg (hpos x)]
    apply pow_le_pow_left₀ (mul_nonneg hb.1 (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
  · filter_upwards with x
    exact pointwise_heat_quotient_limit (E x) (f.val x)

/-- The generator has exactly the maximal multiplier graph. For the
converse, actual L² convergence gives an almost-everywhere convergent
subsequence, whose pointwise scalar derivative identifies the multiplier.
Only countably many representative identities are intersected. -/
theorem spectralHeat_generator_iff (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (f g : Lp ℂ 2 μ) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (spectralHeat μ E hE hpos (positiveTime t) f - f))
      (𝓝[>] 0) (𝓝 (-g)) ↔
        (f, g) ∈ (UV.sourceL2Multiplier μ (fun x => (E x : ℂ))).graph := by
  constructor
  · intro hlim
    obtain ⟨s, hs, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae'
    have hAll : ∀ᵐ x ∂μ, ∀ n : ℕ,
        ((s n : ℂ)⁻¹ • (spectralHeat μ E hE hpos (positiveTime (s n)) f - f)) x =
          (((s n : ℂ)⁻¹ * ((Real.exp (-max (s n) 0 * E x) : ℂ) - 1)) * f x) :=
      ae_all_iff.mpr (fun n => quotient_ae μ E hE hpos f (s n))
    have he : ⇑g =ᵐ[μ] fun x => (E x : ℂ) * f x := by
      filter_upwards [hseq, hAll, Lp.coeFn_neg g] with x hx hrep hneg
      have hpoint := (pointwise_heat_quotient_limit (E x) (f x)).comp hs
      have hseq' := hx.congr (fun n => hrep n)
      have heq := tendsto_nhds_unique hseq' hpoint
      simp only [Pi.neg_apply] at hneg
      rw [hneg] at heq
      exact neg_injective (by simpa only [neg_mul] using heq)
    have hd : f ∈ (UV.sourceL2Multiplier μ (fun x => (E x : ℂ))).domain :=
      (memLp_congr_ae he).mp (Lp.memLp g)
    refine (UV.sourceL2Multiplier μ (fun x => (E x : ℂ))).mem_graph_iff.mpr
      ⟨⟨f, hd⟩, rfl, Lp.ext ?_⟩
    exact (UV.sourceL2Multiplier_coe μ _ ⟨f, hd⟩).trans he.symm
  · intro hp
    obtain ⟨d, rfl, rfl⟩ := (UV.sourceL2Multiplier μ (fun x => (E x : ℂ))).mem_graph_iff.mp hp
    exact spectralHeat_generator μ E hE hpos d

end Spectral

/-- The spatial right generator is minus the maximal self-adjoint
operator whose graph is the closure of the literal magnetic differential
graph established in `literal_magnetic_graph_closure`. -/
theorem spatialHeat_generator {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f : (spatialSpectralOperator hb v).domain) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (spatialHeat hb v (positiveTime t) f.val - f.val))
      (𝓝[>] 0) (𝓝 (-spatialSpectralOperator hb v f)) := by
  let U := landauTransform hb
  let d : (UV.sourceL2Multiplier spectralMeasure (fun z => (landauEnergy b v z : ℂ))).domain :=
    ⟨U f.val, f.property⟩
  have h := (U.symm.continuous.tendsto
    (-UV.sourceL2Multiplier spectralMeasure (fun z => (landauEnergy b v z : ℂ)) d)).comp
      (spectralHeat_generator spectralMeasure (landauEnergy b v)
        (landauEnergy_measurable b v) (landauEnergy_nonneg b v) d)
  change Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
    (U.symm (spectralHeat spectralMeasure (landauEnergy b v) (landauEnergy_measurable b v) (landauEnergy_nonneg b v)
      (positiveTime t) (U f.val)) - f.val)) _ (𝓝 (-(U.symm (UV.sourceL2Multiplier spectralMeasure (fun z => (landauEnergy b v z : ℂ)) d))))
  simpa only [Function.comp_def, map_smul, map_sub, map_neg, d,
    LinearIsometryEquiv.symm_apply_apply] using h

theorem spatialHeat_generator_iff {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f g : SpatialCarrier) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (spatialHeat hb v (positiveTime t) f - f))
      (𝓝[>] 0) (𝓝 (-g)) ↔ (f, g) ∈ (spatialSpectralOperator hb v).graph := by
  constructor
  · intro h
    have hU := ((landauTransform hb).continuous.tendsto (-g)).comp h
    have hSpec : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
        (spectralHeat spectralMeasure (landauEnergy b v)
          (landauEnergy_measurable b v) (landauEnergy_nonneg b v)
            (positiveTime t) (landauTransform hb f) - landauTransform hb f))
        (𝓝[>] 0) (𝓝 (-landauTransform hb g)) := by
      simpa only [Function.comp_def, map_smul, map_sub, map_neg, spatialHeat,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply] using hU
    have hp := (spectralHeat_generator_iff spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v)
        (landauTransform hb f) (landauTransform hb g)).mp hSpec
    exact (UV.sourceUnitaryConjugate_graph_mem_iff _ _ (f, g)).mpr hp
  · intro hp
    obtain ⟨d, rfl, rfl⟩ := (spatialSpectralOperator hb v).mem_graph_iff.mp hp
    exact spatialHeat_generator hb v d

/-- The heat generator's graph is the closure of the actual spatial
function-and-differential pairs, with the conventional minus sign. -/
theorem heat_generator_literal_graph {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    {p : SpatialCarrier × SpatialCarrier |
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
        (spatialHeat hb v (positiveTime t) p.1 - p.1))
        (𝓝[>] 0) (𝓝 (-p.2))} =
      (UV.RootMagneticDifferentialClosure.literalDifferentialGraph hb v).topologicalClosure := by
  rw [UV.RootMagneticDifferentialClosure.literal_magnetic_graph_closure]
  ext p
  exact spatialHeat_generator_iff hb v p.1 p.2

end UV.RootMagneticHeatGenerator

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic heat-generator audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticHeatGenerator.spectralHeat_generator,
    `UV.RootMagneticHeatGenerator.spectralHeat_generator_iff,
    `UV.RootMagneticHeatGenerator.spatialHeat_generator,
    `UV.RootMagneticHeatGenerator.spatialHeat_generator_iff,
    `UV.RootMagneticHeatGenerator.heat_generator_literal_graph
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic heat-generator theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticHeatGenerator).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticHeatGenerator"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic heat-generator axiom {name}"
  Lean.logInfo m!"Magnetic heat-generator public roots: {roots.size}"
  Lean.logInfo m!"Magnetic heat-generator compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic heat-generator transitive axioms: {state.axioms.toList}"
