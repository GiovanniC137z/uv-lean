import UV.CompletionRadialHeatOrder
import UV.ExpandedRadialOperatorHeatPreparation
import Lean.Util.CollectAxioms

/-! Actual charged resolvent and heat comparison.

Both sides are the spectral heat operators of the already constructed
singular Dirichlet Green operators. Continuous representatives of their
resolvents satisfy the original differential equation. A scalar maximum
principle proves resolvent order, continuous-forcing density extends it
to real L², and the strong Euler limit gives heat order. The coefficient
`c` of the Green kernel corresponds to physical charge `3*c` in the
potential `2/r² + (3*c)²/r⁸`.

This closes an operator-order bridge. The normal-spin propositions
also require the actual spin realizations and their uniform bounds;
they are not claimed as consequences of this module alone.
-/

noncomputable section

open Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.RadialHeatOrder

theorem charged_potential_nonnegative (c r : ℝ) : 0 ≤ potential (3*c) r := by
  unfold potential
  positivity

theorem charged_potential_monotone {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : c₀ ≤ c₁) (r : ℝ) : potential (3*c₀) r ≤ potential (3*c₁) r := by
  unfold potential
  apply add_le_add_left
  apply div_le_div_of_nonneg_right
  · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · positivity

/-- The actual resolvent has a continuous Dirichlet representative
with the shifted original ODE; no representative or PDE identity is
assumed by a comparison theorem. -/
theorem charged_resolvent_continuous_ode {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ u d : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure,
        realRadialResolvent hc b e he t (regularRadial f hf) r = u r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (d r) r ∧
        HasDerivAt d ((potential (3*c) r + t⁻¹)*u r - t⁻¹*f r) r) := by
  let v : RealRadialL2 := realRadialResolvent hc b e he t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf - v)
  let u : ℝ → ℝ := greenResponse c g
  have hG : greenOperator hc g = v :=
    realRadialResolvent_green_identity hc b e he ht (regularRadial f hf)
  have hu : Continuous u := greenResponse_continuous hc g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using greenOperator_coe hc g
  let F : ℝ → ℝ := fun r => t⁻¹ * (f r - u r)
  have hF : Continuous F := continuous_const.mul (hf.sub hu)
  have hreg : regularRadial F hF = g := by
    apply Lp.ext
    filter_upwards [regularRadial_coe F hF,
      Lp.coeFn_smul t⁻¹ (regularRadial f hf - v),
      Lp.coeFn_sub (regularRadial f hf) v, regularRadial_coe f hf, hrep]
      with r hfr hgs hsub hff hv
    change regularRadial F hF r = (t⁻¹ • (regularRadial f hf - v)) r
    rw [hfr, hgs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hff, hv]
  refine ⟨u, greenGradient c F, hu, (greenResponse_dirichlet c g).1,
    (greenResponse_dirichlet c g).2, hrep, ?_⟩
  intro r hr
  have ode : HasDerivAt u (greenGradient c F r) r ∧
      HasDerivAt (greenGradient c F) (potential (3*c) r*u r-F r) r := by
    simpa only [hreg] using greenResponse_differential_equation hc F hF hr
  refine ⟨ode.1, ?_⟩
  convert ode.2 using 1
  dsimp only [F]
  ring

/-- At a negative minimum of the difference of the two resolvent
responses, the shifted smaller potential and the nonnegative larger
response force a strictly negative second derivative. -/
theorem shifted_dirichlet_ode_order
    (V₀ V₁ f u₀ u₁ d₀ d₁ : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) (hu₁ : ContinuousOn u₁ (Icc 0 1))
    (hz₀ : u₀ 0 = 0) (hz₁ : u₁ 0 = 0)
    (ho₀ : u₀ 1 = 0) (ho₁ : u₁ 1 = 0)
    (hV₀ : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ V₀ r)
    (hV : ∀ r ∈ Ioo (0 : ℝ) 1, V₀ r ≤ V₁ r)
    (hp₁ : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ u₁ r)
    (hODE₀ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u₀ (d₀ r) r ∧
      HasDerivAt d₀ ((V₀ r+t⁻¹)*u₀ r-t⁻¹*f r) r)
    (hODE₁ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u₁ (d₁ r) r ∧
      HasDerivAt d₁ ((V₁ r+t⁻¹)*u₁ r-t⁻¹*f r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1, u₁ r ≤ u₀ r := by
  have hbar := UV.ExpandedRadialOperator.scalar_barrier_principle
    (fun r => u₀ r-u₁ r) (fun r => d₀ r-d₁ r) (hu₀.sub hu₁)
    (by simp only [hz₀, hz₁, sub_self, le_refl])
    (by simp only [ho₀, ho₁, sub_self, le_refl])
    (fun r hr => (hODE₀ r hr).1.sub (hODE₁ r hr).1)
    (fun r hr hn => by
      have hs : 0 < V₀ r+t⁻¹ :=
        add_pos_of_nonneg_of_pos (hV₀ r hr) (inv_pos.mpr ht)
      have hb : 0 ≤ (V₁ r-V₀ r)*u₁ r :=
        mul_nonneg (sub_nonneg.mpr (hV r hr)) (hp₁ r hr)
      have hnegative : ((V₀ r+t⁻¹)*u₀ r-t⁻¹*f r) -
          ((V₁ r+t⁻¹)*u₁ r-t⁻¹*f r) < 0 := by
        calc
          _ = (V₀ r+t⁻¹)*(u₀ r-u₁ r) - (V₁ r-V₀ r)*u₁ r := by ring
          _ < 0 := sub_neg.mpr ((mul_neg_of_pos_of_neg hs hn).trans_le hb)
      exact ⟨_, hnegative, (hODE₀ r hr).2.sub (hODE₁ r hr).2⟩)
  intro r hr
  exact sub_nonneg.mp (hbar r hr)

theorem charged_resolvent_continuous_order {ι κ : Type*} {c₀ c₁ t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc : c₀ ≤ c₁)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, greenOperator hc₀ (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hc₁ (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ r, 0 ≤ f r) :
    nonnegativeRadial
      (realRadialResolvent hc₀ b₀ e₀ he₀ t (regularRadial f hf) -
        realRadialResolvent hc₁ b₁ e₁ he₁ t (regularRadial f hf)) := by
  obtain ⟨u₀, d₀, hu₀, hz₀, ho₀, hrep₀, hODE₀⟩ :=
    charged_resolvent_continuous_ode hc₀ b₀ e₀ he₀ ht f hf
  obtain ⟨u₁, d₁, hu₁, hz₁, ho₁, hrep₁, hODE₁⟩ :=
    charged_resolvent_continuous_ode hc₁ b₁ e₁ he₁ ht f hf
  have hp₁ : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ u₁ r := by
    apply UV.ExpandedPositiveRadialKernel.continuous_nonnegative_of_ae u₁ hu₁
    filter_upwards [realRadialResolvent_continuous_nonnegative hc₁ b₁ e₁ he₁ ht f hf hp,
      hrep₁] with r hr heq
    rwa [heq] at hr
  have horder := shifted_dirichlet_ode_order (potential (3*c₀)) (potential (3*c₁))
    f u₀ u₁ d₀ d₁ ht hu₀.continuousOn hu₁.continuousOn hz₀ hz₁ ho₀ ho₁
    (fun r _ => charged_potential_nonnegative c₀ r)
    (fun r _ => charged_potential_monotone hc₀.le hc r)
    (fun r hr => hp₁ r ⟨hr.1, hr.2.le⟩) hODE₀ hODE₁
  filter_upwards [Lp.coeFn_sub
    (realRadialResolvent hc₀ b₀ e₀ he₀ t (regularRadial f hf))
    (realRadialResolvent hc₁ b₁ e₁ he₁ t (regularRadial f hf)),
    hrep₀, hrep₁, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
    with r hsub hr₀ hr₁ hr
  rw [hsub, Pi.sub_apply, hr₀, hr₁]
  exact sub_nonneg.mpr (horder r ⟨hr.1.le, hr.2⟩)

theorem charged_resolvent_order {ι κ : Type*} {c₀ c₁ t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc : c₀ ≤ c₁)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, greenOperator hc₀ (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hc₁ (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial
      (realRadialResolvent hc₀ b₀ e₀ he₀ t f - realRadialResolvent hc₁ b₁ e₁ he₁ t f) := by
  have result := bounded_operator_nonnegative_of_continuous_forcing
    (realRadialResolvent hc₀ b₀ e₀ he₀ t - realRadialResolvent hc₁ b₁ e₁ he₁ t)
    (fun u hu hp => by
      simpa only [ContinuousLinearMap.sub_apply] using
        charged_resolvent_continuous_order hc₀ hc₁ hc b₀ e₀ he₀ b₁ e₁ he₁ ht u hu hp) f hf
  simpa only [ContinuousLinearMap.sub_apply] using result

/-- Increasing the actual centrifugal charge decreases the actual
heat response on every nonnegative real L² input. -/
theorem charged_heat_order {ι κ : Type*} {c₀ c₁ t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc : c₀ ≤ c₁)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, greenOperator hc₀ (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hc₁ (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (realRadialHeat hc₀ b₀ e₀ he₀ t f - realRadialHeat hc₁ b₁ e₁ he₁ t f) := by
  unfold realRadialHeat
  apply spectral_heat_order_of_resolvents b₀ (fun i => (e₀ i)⁻¹) _
    b₁ (fun i => (e₁ i)⁻¹) _ ?_ ?_ ?_ ht f hf
  · intro s hs u hu
    exact realRadialResolvent_nonnegative hc₀ b₀ e₀ he₀ hs u hu
  · intro s hs u hu
    exact realRadialResolvent_nonnegative hc₁ b₁ e₁ he₁ hs u hu
  · intro s hs u hu
    exact charged_resolvent_order hc₀ hc₁ hc b₀ e₀ he₀ b₁ e₁ he₁ hs u hu

end UV.RadialHeatOrder

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Charged radial heat comparison audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RadialHeatOrder.charged_potential_nonnegative,
    `UV.RadialHeatOrder.charged_potential_monotone,
    `UV.RadialHeatOrder.charged_resolvent_continuous_ode,
    `UV.RadialHeatOrder.shifted_dirichlet_ode_order,
    `UV.RadialHeatOrder.charged_resolvent_continuous_order,
    `UV.RadialHeatOrder.charged_resolvent_order,
    `UV.RadialHeatOrder.charged_heat_order]
  for name in roots do
    unless env.contains name do throwError "Missing charged radial heat comparison root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved charged radial heat comparison axiom {dependency}"
  Lean.logInfo m!"Charged radial heat comparison roots passed: {roots.size}"
  Lean.logInfo m!"Charged radial heat comparison namespace audit passed: {names.length}"
  Lean.logInfo m!"Charged radial heat comparison transitive axioms: {state.axioms.toList}"
