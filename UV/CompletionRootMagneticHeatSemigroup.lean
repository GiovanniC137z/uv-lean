import UV.CompletionRootMagneticDifferentialClosure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual contractive heat action of the constructed magnetic
operator. The spectral multiplier is a continuous linear operator on
the genuine L² space. Its semigroup law and strong continuity are
proved before transport to spatial L². No heat operator or transfer
identity is supplied as an assumption.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace ComplexConjugate
open UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph

namespace UV.RootMagneticHeatSemigroup

section SpectralHeat

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem l2_square_integral (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 :=
  UV.RootMagneticProductL2.integral_square_norm f

/-- An L² dominated-convergence criterion formulated using separately
proved representatives. It never takes an uncountable intersection of
representative almost-everywhere equalities. -/
theorem l2_tendsto_of_dominated_square {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (f : ι → Lp ℂ 2 μ) (g : Lp ℂ 2 μ)
    (F : ι → X → ℂ) (G : X → ℂ)
    (hF : ∀ i, ⇑(f i) =ᵐ[μ] F i) (hG : ⇑g =ᵐ[μ] G)
    (B : X → ℝ) (hB : Integrable B μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x => F i x - G x) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x - G x‖ ^ 2 ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Tendsto f l (𝓝 g) := by
  have hI : Tendsto (fun i => ∫ x, ‖F i x - G x‖ ^ 2 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => ‖F i x - G x‖ ^ 2) (f := fun _ => (0 : ℝ)) B
      (hm.mono (fun _ h => h.norm.pow 2))
      (hb.mono (fun _ h => h.mono (fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))] using hx))) hB
      (hlim.mono (fun x hx => by
        simpa using ((hx.sub (tendsto_const_nhds (x := G x))).norm.pow 2)))
    simpa only [integral_zero] using h
  have he (i : ι) : (∫ x, ‖F i x - G x‖ ^ 2 ∂μ) = ‖f i - g‖ ^ 2 := by
    rw [← l2_square_integral μ]
    apply integral_congr_ae
    filter_upwards [hF i, hG, Lp.coeFn_sub (f i) g] with x hxF hxG hxSub
    simp only [Pi.sub_apply, hxF, hxG] at hxSub
    rw [hxSub]
  simp_rw [he] at hI
  have hNorm := Real.continuous_sqrt.continuousAt.tendsto.comp hI
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hNorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

private theorem heat_memLp (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    MemLp (fun x => (Real.exp (-(t : ℝ) * E x) : ℂ) * f x) 2 μ := by
  have hm : Measurable (fun x => (Real.exp (-(t : ℝ) * E x) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_const.mul hE).exp)
  apply (Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, hpos x]))

private def heatLinear (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (heat_memLp μ E hE hpos t f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (heat_memLp μ E hE hpos t (f + g)),
      MemLp.coeFn_toLp (heat_memLp μ E hE hpos t f),
      MemLp.coeFn_toLp (heat_memLp μ E hE hpos t g),
      Lp.coeFn_add f g,
      Lp.coeFn_add ((heat_memLp μ E hE hpos t f).toLp _)
        ((heat_memLp μ E hE hpos t g).toLp _)] with x hfg hf hg ha hs
    simp only [Pi.add_apply] at ha hs
    rw [hfg, ha, hs, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (heat_memLp μ E hE hpos t (c • f)),
      MemLp.coeFn_toLp (heat_memLp μ E hE hpos t f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((heat_memLp μ E hE hpos t f).toLp _)] with x hcf hf ha hs
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at ha hs ⊢
    rw [hcf, ha, hs, hf]
    ring

private theorem heatLinear_norm (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    ‖heatLinear μ E hE hpos t f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MemLp.coeFn_toLp (heat_memLp μ E hE hpos t f)] with x hx
  change (heatLinear μ E hE hpos t f) x = _ at hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg, hpos x]))

def spectralHeat (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (heatLinear μ E hE hpos t).mkContinuous 1
    (fun f => by simpa only [one_mul] using heatLinear_norm μ E hE hpos t f)

theorem spectralHeat_ae (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    ⇑(spectralHeat μ E hE hpos t f) =ᵐ[μ]
      fun x => (Real.exp (-(t : ℝ) * E x) : ℂ) * f x :=
  MemLp.coeFn_toLp (heat_memLp μ E hE hpos t f)

theorem spectralHeat_contraction (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) (f : Lp ℂ 2 μ) :
    ‖spectralHeat μ E hE hpos t f‖ ≤ ‖f‖ :=
  heatLinear_norm μ E hE hpos t f

theorem spectralHeat_zero (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) :
    spectralHeat μ E hE hpos 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [spectralHeat_ae μ E hE hpos 0 f] with x hx
  simpa only [NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
    using hx

theorem spectralHeat_add (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (s t : ℝ≥0) :
    spectralHeat μ E hE hpos (s + t) =
      (spectralHeat μ E hE hpos s).comp (spectralHeat μ E hE hpos t) := by
  ext1 f
  apply Lp.ext
  filter_upwards [spectralHeat_ae μ E hE hpos (s + t) f,
    spectralHeat_ae μ E hE hpos s (spectralHeat μ E hE hpos t f),
    spectralHeat_ae μ E hE hpos t f] with x hst hs ht
  change spectralHeat μ E hE hpos (s + t) f x =
    spectralHeat μ E hE hpos s (spectralHeat μ E hE hpos t f) x
  rw [hst, hs, ht, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  simp only [NNReal.coe_add]
  ring

theorem spectralHeat_adjoint (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (t : ℝ≥0) :
    (spectralHeat μ E hE hpos t).adjoint = spectralHeat μ E hE hpos t := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralHeat_ae μ E hE hpos t f,
    spectralHeat_ae μ E hE hpos t g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Strong continuity is obtained by dominated convergence on the
actual spectral L² representatives, with bound 4‖f(x)‖². -/
theorem spectralHeat_strongly_continuous (E : X → ℝ) (hE : Measurable E)
    (hpos : ∀ x, 0 ≤ E x) (f : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ≥0 => spectralHeat μ E hE hpos t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply l2_tendsto_of_dominated_square μ
    (fun s => spectralHeat μ E hE hpos s f) (spectralHeat μ E hE hpos t f)
    (fun s x => (Real.exp (-(s : ℝ) * E x) : ℂ) * f x)
    (fun x => (Real.exp (-(t : ℝ) * E x) : ℂ) * f x)
    (fun s => spectralHeat_ae μ E hE hpos s f) (spectralHeat_ae μ E hE hpos t f)
    (fun x => 4 * ‖f x‖ ^ 2)
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)).const_mul 4)
  · filter_upwards with s
    fun_prop
  · filter_upwards with s
    filter_upwards with x
    have he (r : ℝ≥0) : ‖(Real.exp (-(r : ℝ) * E x) : ℂ) * f x‖ ≤ ‖f x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [r.coe_nonneg, hpos x]))
    have h := (norm_sub_le ((Real.exp (-(s : ℝ) * E x) : ℂ) * f x)
      ((Real.exp (-(t : ℝ) * E x) : ℂ) * f x)).trans (add_le_add (he s) (he t))
    nlinarith [norm_nonneg ((Real.exp (-(s : ℝ) * E x) : ℂ) * f x -
      (Real.exp (-(t : ℝ) * E x) : ℂ) * f x), norm_nonneg (f x)]
  · filter_upwards with x
    have hc : Continuous (fun s : ℝ≥0 => (Real.exp (-(s : ℝ) * E x) : ℂ) * f x) := by
      fun_prop
    exact hc.continuousAt.tendsto

end SpectralHeat

/-- The heat operator is transported by the same explicit Landau
unitary that identifies the literal magnetic differential closure. -/
def spatialHeat {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0) :
    SpatialCarrier →L[ℂ] SpatialCarrier :=
  (landauTransform hb).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((spectralHeat spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) t).comp
        (landauTransform hb).toLinearIsometry.toContinuousLinearMap)

theorem spatialHeat_coefficients {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0)
    (f : SpatialCarrier) :
    ⇑(landauTransform hb (spatialHeat hb v t f)) =ᵐ[spectralMeasure]
      fun z => (Real.exp (-(t : ℝ) * landauEnergy b v z) : ℂ) *
        landauTransform hb f z := by
  change ⇑(landauTransform hb ((landauTransform hb).symm
    (spectralHeat spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) t (landauTransform hb f)))) =ᵐ[_] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact spectralHeat_ae _ _ _ _ _ _

theorem spatialHeat_zero {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    spatialHeat hb v 0 = ContinuousLinearMap.id ℂ SpatialCarrier := by
  ext1 f
  simp [spatialHeat, spectralHeat_zero]

theorem spatialHeat_add {b : ℝ} (hb : b ≠ 0) (v : ℝ) (s t : ℝ≥0) :
    spatialHeat hb v (s + t) = (spatialHeat hb v s).comp (spatialHeat hb v t) := by
  ext1 f
  simp [spatialHeat, spectralHeat_add]

theorem spatialHeat_contraction {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0)
    (f : SpatialCarrier) : ‖spatialHeat hb v t f‖ ≤ ‖f‖ := by
  change ‖(landauTransform hb).symm
    (spectralHeat spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) t (landauTransform hb f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map, ← (landauTransform hb).norm_map f]
  exact spectralHeat_contraction _ _ _ _ _ _

theorem spatialHeat_adjoint {b : ℝ} (hb : b ≠ 0) (v : ℝ) (t : ℝ≥0) :
    (spatialHeat hb v t).adjoint = spatialHeat hb v t := by
  let U := landauTransform hb
  let A := spectralHeat spectralMeasure (landauEnergy b v)
    (landauEnergy_measurable b v) (landauEnergy_nonneg b v) t
  have hA : A = A.adjoint := (spectralHeat_adjoint _ _ _ _ _).symm
  have hsym := (ContinuousLinearMap.eq_adjoint_iff A A).mp hA
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  calc
    ⟪spatialHeat hb v t f, g⟫_ℂ = ⟪U (spatialHeat hb v t f), U g⟫_ℂ :=
      (U.inner_map_map _ _).symm
    _ = ⟪A (U f), U g⟫_ℂ := by
      change ⟪U (U.symm (A (U f))), U g⟫_ℂ = _
      rw [U.apply_symm_apply]
    _ = ⟪U f, A (U g)⟫_ℂ := hsym _ _
    _ = ⟪U f, U (spatialHeat hb v t g)⟫_ℂ := by
      change _ = ⟪U f, U (U.symm (A (U g)))⟫_ℂ
      rw [U.apply_symm_apply]
    _ = ⟪f, spatialHeat hb v t g⟫_ℂ := U.inner_map_map _ _

theorem spatialHeat_strongly_continuous {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (f : SpatialCarrier) : Continuous (fun t : ℝ≥0 => spatialHeat hb v t f) :=
  (landauTransform hb).symm.continuous.comp
    (spectralHeat_strongly_continuous spectralMeasure (landauEnergy b v)
      (landauEnergy_measurable b v) (landauEnergy_nonneg b v) (landauTransform hb f))

end UV.RootMagneticHeatSemigroup

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the magnetic heat-semigroup audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticHeatSemigroup.l2_tendsto_of_dominated_square,
    `UV.RootMagneticHeatSemigroup.spectralHeat_ae,
    `UV.RootMagneticHeatSemigroup.spectralHeat_contraction,
    `UV.RootMagneticHeatSemigroup.spectralHeat_zero,
    `UV.RootMagneticHeatSemigroup.spectralHeat_add,
    `UV.RootMagneticHeatSemigroup.spectralHeat_adjoint,
    `UV.RootMagneticHeatSemigroup.spectralHeat_strongly_continuous,
    `UV.RootMagneticHeatSemigroup.spatialHeat_coefficients,
    `UV.RootMagneticHeatSemigroup.spatialHeat_zero,
    `UV.RootMagneticHeatSemigroup.spatialHeat_add,
    `UV.RootMagneticHeatSemigroup.spatialHeat_contraction,
    `UV.RootMagneticHeatSemigroup.spatialHeat_adjoint,
    `UV.RootMagneticHeatSemigroup.spatialHeat_strongly_continuous
  ]
  for name in roots do
    unless env.contains name do throwError "Missing magnetic heat-semigroup theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticHeatSemigroup).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticHeatSemigroup"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved magnetic heat-semigroup axiom {name}"
  Lean.logInfo m!"Magnetic heat-semigroup public roots: {roots.size}"
  Lean.logInfo m!"Magnetic heat-semigroup compiled declarations: {names.length}"
  Lean.logInfo m!"Magnetic heat-semigroup transitive axioms: {state.axioms.toList}"
