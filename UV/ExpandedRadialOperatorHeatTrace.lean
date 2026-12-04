import UV.ExpandedRadialOperatorHeatConstruction
import UV.ExpandedRadialHeatKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Lean.Util.CollectAxioms

/-! Actual charged heat trace, complete generator domain, and a shared
axiom gate for these source declarations. Both original proof blocks
retain their public names and closed sections. -/

/-! ## ExpandedRadialOperatorHeatTrace -/

/-!
The actual radial heat trace and its finite-duration integral. Tonelli
is applied to the nonnegative literal eigenmode series. In particular,
the proof never restricts a product-almost-everywhere kernel identity
to its diagonal, and all identities allow the value infinity.
-/

noncomputable section HeatTrace

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ENNReal Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem greenEigenmode_square_integral {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (i : ι) :
    (∫ r, (greenEigenmode c (e i) (b i) r)^2 ∂radialMeasure) = 1 := by
  have hp : 0 < e i := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hnorm : ‖b i‖^2 = ∫ r, (greenEigenmode c (e i) (b i) r)^2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [greenEigenmode_coe hc hp.ne' (b i) (he i)] with r hr
    change b i r*b i r = _
    rw [hr, pow_two]
  rw [← hnorm, b.orthonormal.norm_eq_one]
  norm_num

theorem greenEigenmode_square_lintegral {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (i : ι) :
    (∫⁻ r, ENNReal.ofReal ((greenEigenmode c (e i) (b i) r)^2) ∂radialMeasure) = 1 := by
  have hi : Integrable (fun r => (greenEigenmode c (e i) (b i) r)^2) radialMeasure :=
    ((greenEigenmode_continuous hc (e i) (b i)).pow 2).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun r => sq_nonneg (greenEigenmode c (e i) (b i) r))),
    greenEigenmode_square_integral hc b e he i, ENNReal.ofReal_one]

/-- Spatial integration of the actual diagonal gives the spectral
trace. No finiteness of the eigenvalue sum is required. -/
theorem actual_heat_diagonal_lintegral {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    (∫⁻ r, ENNReal.ofReal (spectralHeatDiagonal c b e t r) ∂radialMeasure) =
      ∑' i, ENNReal.ofReal (Real.exp (-(t*(e i)⁻¹))) := by
  letI : Countable ι := actual_green_index_countable hc b e he
  have hdiag (r : ℝ) : ENNReal.ofReal (spectralHeatDiagonal c b e t r) =
      ∑' i, ENNReal.ofReal
        (Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (actual_heat_diagonal_summable hc b e he ht r)
  have hmeas (i : ι) : AEMeasurable (fun r => ENNReal.ofReal
      (Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2)) radialMeasure := by
    have hcont : Continuous (fun r =>
        Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2) :=
      continuous_const.mul ((greenEigenmode_continuous hc (e i) (b i)).pow 2)
    exact hcont.measurable.ennreal_ofReal.aemeasurable
  simp_rw [hdiag]
  rw [lintegral_tsum hmeas]
  apply tsum_congr
  intro i
  simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    greenEigenmode_square_lintegral hc b e he i, mul_one]

theorem finite_time_heat_coefficient_integral {e δ : ℝ} (he : 0 < e) (hδ : 0 ≤ δ) :
    (∫ t in Ioc (0 : ℝ) δ, Real.exp (-(t*e⁻¹))) =
      e*(1-Real.exp (-(δ*e⁻¹))) := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => -e*Real.exp (-(u*e⁻¹)))
      (Real.exp (-(t*e⁻¹))) t := by
    convert ((((hasDerivAt_id t).mul_const e⁻¹).neg.exp).const_mul (-e)) using 1
    field_simp [he.ne']
    rfl
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t*e⁻¹))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ)
    (fun t _ => hd t) (hcont.intervalIntegrable 0 δ)
  rw [intervalIntegral.integral_of_le hδ] at h
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  exact h.trans (by ring)

theorem finite_time_heat_coefficient_lintegral {e δ : ℝ} (he : 0 < e) (hδ : 0 ≤ δ) :
    (∫⁻ t in Ioc (0 : ℝ) δ, ENNReal.ofReal (Real.exp (-(t*e⁻¹)))) =
      ENNReal.ofReal (e*(1-Real.exp (-(δ*e⁻¹)))) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t*e⁻¹))) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(t*e⁻¹))) (Ioc (0 : ℝ) δ) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun t => Real.exp_nonneg _)),
    finite_time_heat_coefficient_integral he hδ]

/-- Exact finite-duration trace identity for the original charged
radial Green eigenbasis. It is valid even when the trace is infinite. -/
theorem actual_heat_time_trace {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ t in Ioc (0 : ℝ) δ,
      ∫⁻ r, ENNReal.ofReal (spectralHeatDiagonal c b e t r) ∂radialMeasure) =
        ∑' i, ENNReal.ofReal (e i*(1-Real.exp (-(δ*(e i)⁻¹)))) := by
  letI : Countable ι := actual_green_index_countable hc b e he
  have hinner : (fun t : ℝ =>
      ∫⁻ r, ENNReal.ofReal (spectralHeatDiagonal c b e t r) ∂radialMeasure)
      =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 δ)]
        (fun t => ∑' i, ENNReal.ofReal (Real.exp (-(t*(e i)⁻¹)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact actual_heat_diagonal_lintegral hc b e he ht.1
  have hmeas (i : ι) : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-(t*(e i)⁻¹)))) ((volume : Measure ℝ).restrict (Ioc 0 δ)) := by
    have hreal : Measurable (fun t : ℝ => Real.exp (-(t*(e i)⁻¹))) := by fun_prop
    exact hreal.ennreal_ofReal.aemeasurable
  rw [lintegral_congr_ae hinner, lintegral_tsum hmeas]
  apply tsum_congr
  intro i
  exact finite_time_heat_coefficient_lintegral
    (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)) hδ

end UV.ExpandedRadialOperator

end HeatTrace

/-! ## ExpandedRadialOperatorHeatGeneratorDomain -/

/-! The complete generator domain of the actual charged radial heat
semigroup. A strong difference-quotient limit determines every literal
Green-basis coefficient and therefore places the vector in the actual
Green range. This is the converse to the already proved domain-wise
derivative theorem. -/

noncomputable section HeatGeneratorDomain

open Set Filter
open UV.CollarEigenmode
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem complexRadialHeat_generator_green {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (u w : ComplexRadialL2)
    (hlim : Tendsto (fun t : ℝ => t⁻¹ • (complexRadialHeat hc b e he t u-u))
      (𝓝[>] (0 : ℝ)) (𝓝 w)) : complexGreen hc (-w) = u := by
  let B := complexRadialBasis b
  have hp (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hcoeff (i : ι) : B.repr w i = -(((e i)⁻¹ : ℝ) : ℂ)*B.repr u i := by
    have hcont : Continuous (fun x : ComplexRadialL2 => B.repr x i) := by
      simp only [B.repr_apply_apply]
      exact continuous_const.inner continuous_id
    have hw := hcont.continuousAt.tendsto.comp hlim
    have hs : Tendsto (fun t => (normalizedHeatSlope ((e i)⁻¹) t : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (normalizedHeatSlope_tendsto (inv_pos.mpr (hp i)))
      simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using h
    have hscalar := hs.mul_const ((((e i)⁻¹ : ℝ) : ℂ)*B.repr u i)
    simp only [neg_one_mul] at hscalar
    have heq : (fun t : ℝ => B.repr (t⁻¹ • (complexRadialHeat hc b e he t u-u)) i)
        =ᶠ[𝓝[>] 0] (fun t => (normalizedHeatSlope ((e i)⁻¹) t : ℂ)*
          ((((e i)⁻¹ : ℝ) : ℂ)*B.repr u i)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_sub, lp.coeFn_sub, Pi.sub_apply]
      change ((t⁻¹ : ℝ) : ℂ)*
        ((complexRadialBasis b).repr (complexRadialHeat hc b e he t u) i-B.repr u i) = _
      rw [complexRadialHeat_repr, heatCoefficient_of_nonneg _ ht.le]
      simp only [normalizedHeatSlope, if_pos ht, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [ht.ne', (hp i).ne']
      dsimp only [B]
      ring
    have hi := tendsto_nhds_unique hw ((tendsto_congr' heq).mpr hscalar)
    simpa only [neg_mul] using hi
  apply B.repr.injective
  apply lp.ext
  funext i
  rw [complexGreen_basis_coeff hc B e (complexGreen_basis hc b e he),
    map_neg, lp.coeFn_neg, Pi.neg_apply, hcoeff, Complex.ofReal_inv]
  field_simp [(hp i).ne']

theorem complexRadialHeat_generator_iff {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    (u w : ComplexRadialL2) :
    Tendsto (fun t : ℝ => t⁻¹ • (complexRadialHeat hc b e he t u-u))
        (𝓝[>] (0 : ℝ)) (𝓝 w) ↔
      ∃ v : (complexRadialOperator hc).domain,
        (v : ComplexRadialL2) = u ∧ -complexRadialOperator hc v = w := by
  constructor
  · intro hlim
    refine ⟨rangeVector (complexGreen hc) (-w),
      complexRadialHeat_generator_green hc b e he u w hlim, ?_⟩
    rw [complexRadialOperator_green, neg_neg]
  · rintro ⟨v, hv, hw⟩
    rw [← hv, ← hw]
    exact complexRadialHeat_generator hc b e he v

end UV.ExpandedRadialOperator

end HeatGeneratorDomain

/-! The literal Green-row heat kernel has the same diagonal at every
radius as the actual eigenmode series. This pointwise identity is
proved by Parseval; no product-almost-everywhere identity is restricted
to the diagonal. -/

noncomputable section HeatKernelDiagonal

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedSpectralHeat UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace ENNReal

namespace UV.ExpandedRadialOperator

theorem greenRow_basis_coefficient {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (r : ℝ) (i : ι) :
    b.repr (greenRow hc r) i = e i*greenEigenmode c (e i) (b i) r := by
  have hp : 0 < e i := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  rw [b.repr_apply_apply, real_inner_comm, greenRow_pair]
  change greenResponse c (b i) r = e i*(greenResponse c (b i) r/e i)
  exact ((mul_comm (e i) (greenResponse c (b i) r/e i)).trans
    (div_mul_cancel₀ _ hp.ne')).symm

theorem charged_heatKernel_diagonal {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (chargedRadialHeatData hc b e he).heatKernel t r r =
      spectralHeatDiagonal c b e t r := by
  have hp (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  let P := powerHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (hp i)).le) 2 ht
  have hsum := b.hasSum_inner_mul_inner (greenRow hc r) (P (greenRow hc r))
  have hterm (i : ι) :
      ⟪greenRow hc r, b i⟫_ℝ * ⟪b i, P (greenRow hc r)⟫_ℝ =
        Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2 := by
    rw [real_inner_comm (b i) (greenRow hc r),
      ← b.repr_apply_apply (greenRow hc r) i,
      ← b.repr_apply_apply (P (greenRow hc r)) i]
    change b.repr (greenRow hc r) i *
      b.repr (powerHeat b (fun i => (e i)⁻¹)
        (fun i => (inv_pos.mpr (hp i)).le) 2 ht (greenRow hc r)) i = _
    rw [powerHeat_repr, greenRow_basis_coefficient hc b e he r i]
    calc
      _ = ((e i)⁻¹*e i)^2 *
          (Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hp i).ne', one_pow, one_mul]
  have hseries : HasSum (fun i =>
      Real.exp (-(t*(e i)⁻¹))*(greenEigenmode c (e i) (b i) r)^2)
      ⟪greenRow hc r, P (greenRow hc r)⟫_ℝ := by
    convert hsum using 1
    funext i
    exact (hterm i).symm
  have hrow : (chargedRadialHeatData hc b e he).row r = greenRow hc r :=
    kernelRow_charged hc r
  rw [RadialHeatData.heatKernel, hrow]
  change ⟪greenRow hc r, powerHeatFunction b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (hp i)).le) 2 t (greenRow hc r)⟫_ℝ = _
  rw [powerHeatFunction, dif_pos ht]
  exact hseries.tsum_eq.symm

theorem charged_heatKernel_spatial_trace {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    (∫⁻ r, ENNReal.ofReal ((chargedRadialHeatData hc b e he).heatKernel t r r)
      ∂radialMeasure) = ∑' i, ENNReal.ofReal (Real.exp (-(t*(e i)⁻¹))) := by
  simp_rw [charged_heatKernel_diagonal hc b e he ht]
  exact actual_heat_diagonal_lintegral hc b e he ht

theorem charged_heatKernel_time_trace {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ t in Ioc (0 : ℝ) δ,
      ∫⁻ r, ENNReal.ofReal ((chargedRadialHeatData hc b e he).heatKernel t r r)
        ∂radialMeasure) =
      ∑' i, ENNReal.ofReal (e i*(1-Real.exp (-(δ*(e i)⁻¹)))) := by
  have hdiag : (fun t : ℝ =>
      ∫⁻ r, ENNReal.ofReal ((chargedRadialHeatData hc b e he).heatKernel t r r)
        ∂radialMeasure) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 δ)]
      (fun t => ∫⁻ r, ENNReal.ofReal (spectralHeatDiagonal c b e t r) ∂radialMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply lintegral_congr
    intro r
    rw [charged_heatKernel_diagonal hc b e he ht.1]
  rw [lintegral_congr_ae hdiag]
  exact actual_heat_time_trace hc b e he hδ

end UV.ExpandedRadialOperator

end HeatKernelDiagonal

run_cmd do
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedRadialOperator.greenEigenmode_square_integral,
    `UV.ExpandedRadialOperator.greenEigenmode_square_lintegral,
    `UV.ExpandedRadialOperator.actual_heat_diagonal_lintegral,
    `UV.ExpandedRadialOperator.finite_time_heat_coefficient_integral,
    `UV.ExpandedRadialOperator.finite_time_heat_coefficient_lintegral,
    `UV.ExpandedRadialOperator.actual_heat_time_trace,
    `UV.ExpandedRadialOperator.complexRadialHeat_generator_green,
    `UV.ExpandedRadialOperator.complexRadialHeat_generator_iff,
    `UV.ExpandedRadialOperator.greenRow_basis_coefficient,
    `UV.ExpandedRadialOperator.charged_heatKernel_diagonal,
    `UV.ExpandedRadialOperator.charged_heatKernel_spatial_trace,
    `UV.ExpandedRadialOperator.charged_heatKernel_time_trace]
  for name in roots do
    unless env.contains name do throwError "Missing heat trace/generator declaration {name}"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let generated := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedRadialOperator).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedRadialOperator" then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
    for name in generated do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved heat trace/generator axiom {dependency}"
  Lean.logInfo m!"Heat trace/generator roots passed: {roots.size} declarations"
  Lean.logInfo m!"Heat trace/generator namespace audit passed: {generated.length} declarations"
  Lean.logInfo m!"Heat trace/generator transitive axioms: {state.axioms.toList}"
