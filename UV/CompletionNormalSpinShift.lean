import UV.CompletionNormalSpinFriedrichs
import UV.CompletionRadialChargedHeatComparison
import Lean.Util.CollectAxioms

/-! Actual constant shifts of the constructed spin heat operator.

The shifted resolvent solves the original Green equation with the
constant shift in its forcing. Its continuous representative therefore
solves the shifted differential equation. Positivity is obtained by the
maximum principle. The spectral heat shift is proved coefficientwise,
including its exact exponential scalar.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (spectralResolvent spectralResolvent_repr
  spectralHeat spectralHeat_repr resolventCoefficient heatCoefficient_of_nonneg
  symmetric_real_basis_coeff nonnegativeRadial)
open scoped Topology InnerProductSpace

namespace UV.RadialHeatOrder

theorem spectralResolvent_shift_green_identity {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E →L[ℝ] E) (hG : G.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (hp : ∀ i, 0 < e i)
    (he : ∀ i, G (b i) = e i • b i) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (f : E) :
    let R := spectralResolvent b (fun i => (e i)⁻¹+a)
      (fun i => add_nonneg (inv_nonneg.mpr (hp i).le) ha) t
    G (t⁻¹ • (f-R f) - a • R f) = R f := by
  dsimp only
  apply b.repr.injective
  apply lp.ext
  funext i
  have hpi : 0 < e i := hp i
  have hd : 1+t*((e i)⁻¹+a) ≠ 0 := ne_of_gt (by positivity)
  rw [symmetric_real_basis_coeff G hG b e he]
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, spectralResolvent_repr,
    resolventCoefficient, max_eq_left ht.le]
  field_simp [ht.ne', hpi.ne', hd]
  ring

theorem spectralHeat_shift {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (f : E) :
    spectralHeat b (fun i => rate i+a) (fun i => add_nonneg (hrate i) ha) t f =
      exp (-(t*a)) • spectralHeat b rate hrate t f := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralHeat_repr, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, spectralHeat_repr]
  simp only [heatCoefficient_of_nonneg _ ht]
  rw [show -(t*(rate i+a)) = -(t*a) + -(t*rate i) by ring, exp_add]
  change (exp (-(t*a)) * exp (-(t*rate i))) * b.repr f i = exp (-(t*a)) * (exp (-(t*rate i)) * b.repr f i)
  ring

end UV.RadialHeatOrder

namespace UV.NormalSpin

def shiftedResolvent {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (a : ℝ) (ha : 0 ≤ a) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralResolvent b (fun i => (e i)⁻¹+a)
    (fun i => add_nonneg (inv_nonneg.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i)).le) ha) t

def shiftedHeat {ι : Type*} {ν : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (a : ℝ) (ha : 0 ≤ a) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralHeat b (fun i => (e i)⁻¹+a)
    (fun i => add_nonneg (inv_nonneg.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i)).le) ha) t

theorem shiftedHeat_eq {ι : Type*} {ν a t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (f : RealRadialL2) :
    shiftedHeat hν b e he a ha t f = exp (-(t*a)) • realHeat hν b e he t f :=
  UV.RadialHeatOrder.spectralHeat_shift b (fun i => (e i)⁻¹) _ ha ht f

theorem shiftedResolvent_green_identity {ι : Type*} {ν a t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ha : 0 ≤ a) (ht : 0 < t)
    (f : RealRadialL2) :
    greenOperator hν (t⁻¹ • (f-shiftedResolvent hν b e he a ha t f) -
      a • shiftedResolvent hν b e he a ha t f) = shiftedResolvent hν b e he a ha t f :=
  UV.RadialHeatOrder.spectralResolvent_shift_green_identity (greenOperator hν)
    (greenOperator_symmetric hν) b e
    (fun i => greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i))
    he ha ht f

theorem shiftedResolvent_continuous_ode {ι : Type*} {ν a t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ha : 0 ≤ a) (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ u d : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure,
        shiftedResolvent hν b e he a ha t (regularRadial f hf) r = u r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (d r) r ∧
        HasDerivAt d ((potential ν r+a+t⁻¹)*u r-t⁻¹*f r) r) := by
  let v := shiftedResolvent hν b e he a ha t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf-v) - a • v
  let u := greenResponse ν g
  have hG : greenOperator hν g = v := shiftedResolvent_green_identity hν b e he ha ht _
  have hu : Continuous u := greenResponse_continuous hν g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using greenOperator_coe hν g
  let F := fun r => t⁻¹*(f r-u r)-a*u r
  have hF : Continuous F := (continuous_const.mul (hf.sub hu)).sub (continuous_const.mul hu)
  have hreg : regularRadial F hF = g := by
    apply Lp.ext
    filter_upwards [regularRadial_coe F hF,
      Lp.coeFn_sub (t⁻¹ • (regularRadial f hf-v)) (a • v),
      Lp.coeFn_smul t⁻¹ (regularRadial f hf-v), Lp.coeFn_smul a v,
      Lp.coeFn_sub (regularRadial f hf) v, regularRadial_coe f hf, hrep]
      with r hfr hout hgs hsa hsub hff hv
    change regularRadial F hF r = (t⁻¹ • (regularRadial f hf-v)-a • v) r
    simp only [hfr, hout, Pi.sub_apply, hgs, hsa, Pi.smul_apply, smul_eq_mul,
      hsub, hff, hv, F]
  refine ⟨u, greenGradient ν F, hu, (greenResponse_dirichlet ν g).1,
    (greenResponse_dirichlet ν g).2, hrep, ?_⟩
  intro r hr
  have ode : HasDerivAt u (greenGradient ν F r) r ∧
      HasDerivAt (greenGradient ν F) (potential ν r*u r-F r) r := by
    simpa only [hreg] using greenResponse_differential_equation hν F hF hr
  refine ⟨ode.1, ?_⟩
  convert ode.2 using 1
  dsimp only [F]
  ring

theorem shiftedResolvent_continuous_nonnegative {ι : Type*} {ν a t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ha : 0 ≤ a) (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ r, 0 ≤ f r) :
    nonnegativeRadial (shiftedResolvent hν b e he a ha t (regularRadial f hf)) := by
  obtain ⟨u, d, hu, h₀, h₁, hrep, hODE⟩ :=
    shiftedResolvent_continuous_ode hν b e he ha ht f hf
  have hbar := UV.ExpandedRadialOperator.shifted_dirichlet_ode_nonnegative
    u d (fun r => potential ν r+a) f ht hu.continuousOn h₀.ge h₁.ge
    (fun r hr => add_nonneg (potential_positive hν hr.1).le ha)
    (fun r _ => hp r) (fun r hr => (hODE r hr).1) (fun r hr => (hODE r hr).2)
  filter_upwards [hrep, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr hs
  rw [hr]
  exact hbar r ⟨hs.1.le, hs.2⟩

theorem shiftedResolvent_nonnegative {ι : Type*} {ν a t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i) (ha : 0 ≤ a) (ht : 0 < t) :
    ∀ f, nonnegativeRadial f →
      nonnegativeRadial (shiftedResolvent hν b e he a ha t f) :=
  UV.ExpandedRadialOperator.bounded_operator_nonnegative_of_continuous_forcing _
    (shiftedResolvent_continuous_nonnegative hν b e he ha ht)

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin shifted heat audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RadialHeatOrder.spectralResolvent_shift_green_identity,
    `UV.RadialHeatOrder.spectralHeat_shift,
    `UV.NormalSpin.shiftedHeat_eq,
    `UV.NormalSpin.shiftedResolvent_green_identity,
    `UV.NormalSpin.shiftedResolvent_continuous_ode,
    `UV.NormalSpin.shiftedResolvent_continuous_nonnegative,
    `UV.NormalSpin.shiftedResolvent_nonnegative]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin shifted heat root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin shifted heat axiom {dependency}"
  Lean.logInfo m!"Normal spin shifted heat roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin shifted heat namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin shifted heat transitive axioms: {state.axioms.toList}"
