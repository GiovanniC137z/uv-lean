import UV.CompletionRootMagneticCoreDerivatives

/-! Identification of the literal magnetic differential action on the
genuine finite-Hermite/compact-momentum graph core. Every derivative and
inverse Fourier representative used here was constructed in the preceding
modules. The action is the Landau-gauge scalar expression in four spatial
coordinates, with the normal Cartan contribution `v^2`.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform
open UV.RootMagneticSpatialGraph UV.RootMagneticSmoothCore
open UV.RootMagneticCoreRepresentatives UV.RootMagneticCoreDerivatives

namespace UV.RootMagneticDifferentialAction

def transverseFirst (F : (ℝ × Transverse) → ℂ) (j : Fin 3)
    (p : ℝ × Transverse) : ℂ :=
  deriv (fun t : ℝ => F (p.1, p.2 + t • EuclideanSpace.single j 1)) 0

def transverseSecond (F : (ℝ × Transverse) → ℂ) (j : Fin 3)
    (p : ℝ × Transverse) : ℂ :=
  deriv (deriv (fun t : ℝ => F (p.1, p.2 + t • EuclideanSpace.single j 1))) 0

/-- The literal scalar operator
`-partial_1^2 -(partial_2+i*b*x1)^2 -partial_3^2 -partial_4^2 +v^2`,
expanded using derivatives along the displayed coordinate axes. -/
def magneticDifferential (b v : ℝ) (F : (ℝ × Transverse) → ℂ)
    (p : ℝ × Transverse) : ℂ :=
  -deriv (deriv (fun x : ℝ => F (x, p.2))) p.1 -
    transverseSecond F 0 p - transverseSecond F 1 p - transverseSecond F 2 p -
    (2 * Complex.I * (b : ℂ) * (p.1 : ℂ)) * transverseFirst F 0 p +
    ((((b * p.1) ^ 2 + v ^ 2 : ℝ) : ℂ)) * F p

private theorem kernel_integrand_integrable (b : ℝ) (g : ℝ → ℂ) (hg : Continuous g)
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) :
    Integrable (fun k : Transverse => Complex.exp ((inner ℝ y k : ℂ) * Complex.I) *
      (g (x + k 0 / b) * f.val k)) (physicalMomentumMeasure Transverse) := by
  have hF : Continuous (fun k : Transverse => Complex.exp ((inner ℝ y k : ℂ) * Complex.I) *
      (g (x + k 0 / b) * f.val k)) := by
    have hf := f.val.continuous
    fun_prop
  exact hF.integrable_of_hasCompactSupport f.property.mul_left.mul_left

/-- The differential expression acts on every actual core function by
the same real Landau energy multiplier used in the maximal graph. -/
theorem magneticDifferential_core {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (n : ℕ) (f : CompactAmplitude) (p : ℝ × Transverse) :
    magneticDifferential b v (spatialCoreFunction b n f) p =
      spatialCoreFunction b n (weightedAmplitude b v n f) p := by
  rcases p with ⟨x, y⟩
  let ψ := UV.RootMagnetic.normalizedLandauMode |b| n
  have hψ : ContDiff ℝ 2 ψ := (normalizedMode_smooth |b| n).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hψ₁ : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hψ₂ : Continuous (deriv (deriv ψ)) := (hψ₁.deriv' : ContDiff ℝ 0 _).continuous
  let phase : Transverse → ℂ := fun k => Complex.exp ((inner ℝ y k : ℂ) * Complex.I)
  let A : Transverse → ℂ := fun k => phase k * (deriv (deriv ψ) (x + k 0 / b) * f.val k)
  let B : Fin 3 → Transverse → ℂ := fun j k =>
    phase k * (ψ (x + k 0 / b) * (momentumAmplitude j (momentumAmplitude j f)).val k)
  let C : Transverse → ℂ := fun k => phase k * (ψ (x + k 0 / b) * (momentumAmplitude 0 f).val k)
  let D : Transverse → ℂ := fun k => phase k * (ψ (x + k 0 / b) * f.val k)
  let c : ℂ := 2 * Complex.I * (b : ℂ) * (x : ℂ)
  let m : ℂ := (((b * x) ^ 2 + v ^ 2 : ℝ) : ℂ)
  have hA : Integrable A (physicalMomentumMeasure Transverse) :=
    kernel_integrand_integrable b (deriv (deriv ψ)) hψ₂ f x y
  have hB (j : Fin 3) : Integrable (B j) (physicalMomentumMeasure Transverse) :=
    kernel_integrand_integrable b ψ hψ.continuous (momentumAmplitude j (momentumAmplitude j f)) x y
  have hC : Integrable C (physicalMomentumMeasure Transverse) :=
    kernel_integrand_integrable b ψ hψ.continuous (momentumAmplitude 0 f) x y
  have hD : Integrable D (physicalMomentumMeasure Transverse) :=
    kernel_integrand_integrable b ψ hψ.continuous f x y
  have hLinear :
      (∫ k, -A k - B 0 k - B 1 k - B 2 k - c * C k + m * D k
        ∂physicalMomentumMeasure Transverse) =
      -(∫ k, A k ∂physicalMomentumMeasure Transverse) -
        (∫ k, B 0 k ∂physicalMomentumMeasure Transverse) -
        (∫ k, B 1 k ∂physicalMomentumMeasure Transverse) -
        (∫ k, B 2 k ∂physicalMomentumMeasure Transverse) -
        c * (∫ k, C k ∂physicalMomentumMeasure Transverse) +
        m * (∫ k, D k ∂physicalMomentumMeasure Transverse) := by
    erw [integral_add ((((hA.neg.sub (hB 0)).sub (hB 1)).sub (hB 2)).sub (hC.const_mul c))
        (hD.const_mul m),
      integral_sub (((hA.neg.sub (hB 0)).sub (hB 1)).sub (hB 2)) (hC.const_mul c),
      integral_sub ((hA.neg.sub (hB 0)).sub (hB 1)) (hB 2),
      integral_sub (hA.neg.sub (hB 0)) (hB 1), integral_sub hA.neg (hB 0),
      integral_neg, integral_const_mul, integral_const_mul]
  have hPoint (k : Transverse) :
      -A k - B 0 k - B 1 k - B 2 k - c * C k + m * D k =
        phase k * (ψ (x + k 0 / b) * (weightedAmplitude b v n f).val k) := by
    have hODE := normalized_mode_eigen (abs_pos.mpr hb) n (x + k 0 / b)
    have hPotential : (|b| * (x + k 0 / b)) ^ 2 = (b * x + k 0) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [hb]
    rw [hPotential] at hODE
    change -deriv (deriv ψ) _ + (((b * x + k 0) ^ 2 : ℝ) : ℂ) * ψ _ =
      (UV.RootMagnetic.landauLevel |b| n : ℂ) * ψ _ at hODE
    dsimp only [A, B, C, D, c, m]
    simp only [momentumAmplitude_apply, weightedAmplitude_apply]
    unfold landauEnergy
    push_cast at hODE ⊢
    linear_combination (norm := ring_nf)
      (phase k * f.val k) * hODE -
      (phase k * ψ (x + k 0 / b) * f.val k *
        ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 +
          2 * (b : ℂ) * (x : ℂ) * (k 0 : ℂ))) * Complex.I_sq
  change -deriv (deriv (fun r => kernelIntegral b ψ f r y)) x -
      deriv (deriv (fun t : ℝ => kernelIntegral b ψ f x (y + t • EuclideanSpace.single 0 1))) 0 -
      deriv (deriv (fun t : ℝ => kernelIntegral b ψ f x (y + t • EuclideanSpace.single 1 1))) 0 -
      deriv (deriv (fun t : ℝ => kernelIntegral b ψ f x (y + t • EuclideanSpace.single 2 1))) 0 -
      c * deriv (fun t : ℝ => kernelIntegral b ψ f x (y + t • EuclideanSpace.single 0 1)) 0 +
      m * kernelIntegral b ψ f x y = _
  rw [radial_kernel_second b ψ hψ,
    transverse_kernel_second b ψ hψ.continuous,
    transverse_kernel_second b ψ hψ.continuous,
    transverse_kernel_second b ψ hψ.continuous,
    transverse_kernel_first b ψ hψ.continuous]
  calc
    _ = ∫ k, -A k - B 0 k - B 1 k - B 2 k - c * C k + m * D k
        ∂physicalMomentumMeasure Transverse := hLinear.symm
    _ = ∫ k, phase k * (ψ (x + k 0 / b) * (weightedAmplitude b v n f).val k)
        ∂physicalMomentumMeasure Transverse := integral_congr_ae (Eventually.of_forall hPoint)
    _ = _ := rfl

theorem magneticDifferential_core_memLp {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (n : ℕ) (f : CompactAmplitude) :
    MemLp (magneticDifferential b v (spatialCoreFunction b n f)) 2
      ((volume : Measure ℝ).prod (volume : Measure Transverse)) := by
  rw [funext (magneticDifferential_core hb v n f)]
  exact spatialCoreFunction_memLp hb n (weightedAmplitude b v n f)

theorem spatialCoreVector_graph {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (n : ℕ) (f : CompactAmplitude) :
    (spatialCoreVector hb n f, spatialCoreVector hb n (weightedAmplitude b v n f)) ∈
      (spatialSpectralOperator hb v).graph := by
  change (spatialCoreVector hb n f, spatialCoreVector hb n (weightedAmplitude b v n f)) ∈
    (UV.sourceUnitaryConjugate (landauTransform hb)
      (UV.RootMagneticGraphCoreCriterion.realMultiplier spectralMeasure (landauEnergy b v))).graph
  rw [UV.sourceUnitaryConjugate_graph_mem_iff]
  simp only [spatialCoreVector, LinearIsometryEquiv.apply_symm_apply]
  exact (UV.RootMagneticGraphCoreCriterion.realMultiplier spectralMeasure
    (landauEnergy b v)).mem_graph_iff.mpr
      ⟨⟨modeVector n f, modeVector_mem_domain b v n f⟩, rfl, modeVector_image b v n f⟩

/-- The actual L² function and its literal magnetic differential
expression lie in the constructed graph, with no spectral action premise. -/
theorem literalCore_graph {b : ℝ} (hb : b ≠ 0) (v : ℝ)
    (n : ℕ) (f : CompactAmplitude) :
    ((spatialCoreFunction_memLp hb n f).toLp (spatialCoreFunction b n f),
      (magneticDifferential_core_memLp hb v n f).toLp
        (magneticDifferential b v (spatialCoreFunction b n f))) ∈
      (spatialSpectralOperator hb v).graph := by
  have hF : (spatialCoreFunction_memLp hb n f).toLp (spatialCoreFunction b n f) =
      spatialCoreVector hb n f := Lp.ext
        ((spatialCoreFunction_memLp hb n f).coeFn_toLp.trans (spatialCoreVector_ae hb n f).symm)
  have hDF : (magneticDifferential_core_memLp hb v n f).toLp
        (magneticDifferential b v (spatialCoreFunction b n f)) =
      spatialCoreVector hb n (weightedAmplitude b v n f) := by
    apply Lp.ext
    apply (magneticDifferential_core_memLp hb v n f).coeFn_toLp.trans
    rw [funext (magneticDifferential_core hb v n f)]
    exact (spatialCoreVector_ae hb n (weightedAmplitude b v n f)).symm
  rw [hF, hDF]
  exact spatialCoreVector_graph hb v n f

end UV.RootMagneticDifferentialAction

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the literal magnetic differential-action audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticDifferentialAction.magneticDifferential_core,
    `UV.RootMagneticDifferentialAction.magneticDifferential_core_memLp,
    `UV.RootMagneticDifferentialAction.spatialCoreVector_graph,
    `UV.RootMagneticDifferentialAction.literalCore_graph
  ]
  for name in roots do
    unless env.contains name do throwError "Missing literal magnetic differential-action theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticDifferentialAction).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticDifferentialAction"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved literal magnetic differential-action axiom {name}"
  Lean.logInfo m!"Literal magnetic differential-action public roots: {roots.size}"
  Lean.logInfo m!"Literal magnetic differential-action compiled declarations: {names.length}"
  Lean.logInfo m!"Literal magnetic differential-action transitive axioms: {state.axioms.toList}"
