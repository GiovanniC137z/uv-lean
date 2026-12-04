import UV.CompletionNormalSpinShift
import Lean.Util.CollectAxioms

/-! Domination by the actual scalar charged heat operator.

For every fixed positive resonance charge the literal spin potential,
after an explicit finite scalar shift, dominates 2/r²+ν²/r⁸. The actual
continuous resolvent equations and maximum principle give order. The
strong Euler limit, followed by the proved exponential shift identity,
gives the actual semigroup domination used for weighted finiteness.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (nonnegativeRadial realRadialResolvent realRadialHeat)
open scoped Topology

namespace UV.NormalSpin

def scalarShift (ν : ℝ) : ℝ := 2 / (min 1 ν)^2

theorem scalarShift_nonnegative (ν : ℝ) : 0 ≤ scalarShift ν := by
  unfold scalarShift
  positivity

theorem scalar_potential_le_shift {ν r : ℝ} (hν : 0 < ν)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    UV.CollarEigenmode.potential ν r ≤ potential ν r + scalarShift ν := by
  let a := min 1 ν
  have ha : 0 < a := lt_min zero_lt_one hν
  unfold UV.CollarEigenmode.potential potential scalarShift
  by_cases hra : r ≤ a
  · have hpow : r^3 ≤ r := by
      calc
        r^3 = r*r^2 := by ring
        _ ≤ r := mul_le_of_le_one_right hr.1.le (pow_le_one₀ hr.1.le hr.2)
    have hrc : r^3 ≤ ν := hpow.trans (hra.trans (min_le_right _ _))
    have hp : 2/r^2 ≤ 4*ν/r^5 := by
      apply (div_le_div_iff₀ (pow_pos hr.1 2) (pow_pos hr.1 5)).mpr
      calc
        _ = (2*r^3)*r^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [show 0 ≤ 2/(min 1 ν)^2 by positivity]
  · have hp : 2/r^2 ≤ 2/a^2 := div_le_div_of_nonneg_left
      (by norm_num) (pow_pos ha 2) (pow_le_pow_left₀ ha.le (le_of_not_ge hra) 2)
    have hnn : 0 ≤ 4*ν/r^5 := div_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hν.le) (pow_nonneg hr.1.le 5)
    change 2/r^2+ν^2/r^8 ≤ ν^2/r^8+4*ν/r^5+2/a^2
    linarith

theorem shifted_resolvent_scalar_continuous_order {ι κ : Type*} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hcharge : 3*c = ν)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, UV.CollarEigenmode.greenOperator hc (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hν (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ r, 0 ≤ f r) :
    nonnegativeRadial
      (realRadialResolvent hc b₀ e₀ he₀ t (regularRadial f hf) -
        shiftedResolvent hν b₁ e₁ he₁ (scalarShift ν) (scalarShift_nonnegative ν) t
          (regularRadial f hf)) := by
  obtain ⟨u₀, d₀, hu₀, hz₀, ho₀, hrep₀, hODE₀⟩ :=
    UV.RadialHeatOrder.charged_resolvent_continuous_ode hc b₀ e₀ he₀ ht f hf
  obtain ⟨u₁, d₁, hu₁, hz₁, ho₁, hrep₁, hODE₁⟩ :=
    shiftedResolvent_continuous_ode hν b₁ e₁ he₁ (scalarShift_nonnegative ν) ht f hf
  have hp₁ : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ u₁ r := by
    apply UV.ExpandedPositiveRadialKernel.continuous_nonnegative_of_ae u₁ hu₁
    filter_upwards [shiftedResolvent_continuous_nonnegative hν b₁ e₁ he₁
      (scalarShift_nonnegative ν) ht f hf hp, hrep₁] with r hr heq
    rwa [heq] at hr
  have horder := UV.RadialHeatOrder.shifted_dirichlet_ode_order
    (UV.CollarEigenmode.potential (3*c)) (fun r => potential ν r+scalarShift ν)
    f u₀ u₁ d₀ d₁ ht hu₀.continuousOn hu₁.continuousOn hz₀ hz₁ ho₀ ho₁
    (fun r _ => UV.RadialHeatOrder.charged_potential_nonnegative c r)
    (fun r hr => by rw [hcharge]; exact scalar_potential_le_shift hν ⟨hr.1, hr.2.le⟩)
    (fun r hr => hp₁ r ⟨hr.1, hr.2.le⟩) hODE₀ hODE₁
  filter_upwards [Lp.coeFn_sub
    (realRadialResolvent hc b₀ e₀ he₀ t (regularRadial f hf))
    (shiftedResolvent hν b₁ e₁ he₁ (scalarShift ν) (scalarShift_nonnegative ν) t
      (regularRadial f hf)),
    hrep₀, hrep₁, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
    with r hsub hr₀ hr₁ hr
  rw [hsub, Pi.sub_apply, hr₀, hr₁]
  exact sub_nonneg.mpr (horder r ⟨hr.1.le, hr.2⟩)

theorem shifted_resolvent_scalar_order {ι κ : Type*} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hcharge : 3*c = ν)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, UV.CollarEigenmode.greenOperator hc (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hν (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (realRadialResolvent hc b₀ e₀ he₀ t f -
      shiftedResolvent hν b₁ e₁ he₁ (scalarShift ν) (scalarShift_nonnegative ν) t f) := by
  have h := UV.ExpandedRadialOperator.bounded_operator_nonnegative_of_continuous_forcing
    (realRadialResolvent hc b₀ e₀ he₀ t -
      shiftedResolvent hν b₁ e₁ he₁ (scalarShift ν) (scalarShift_nonnegative ν) t)
    (fun u hu hp => by
      simpa only [ContinuousLinearMap.sub_apply] using
        shifted_resolvent_scalar_continuous_order hν hc hcharge b₀ e₀ he₀ b₁ e₁ he₁ ht u hu hp)
    f hf
  simpa only [ContinuousLinearMap.sub_apply] using h

theorem shifted_heat_scalar_order {ι κ : Type*} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hcharge : 3*c = ν)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, UV.CollarEigenmode.greenOperator hc (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hν (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (realRadialHeat hc b₀ e₀ he₀ t f -
      shiftedHeat hν b₁ e₁ he₁ (scalarShift ν) (scalarShift_nonnegative ν) t f) := by
  unfold realRadialHeat shiftedHeat
  apply UV.RadialHeatOrder.spectral_heat_order_of_resolvents
    b₀ (fun i => (e₀ i)⁻¹) _ b₁ (fun i => (e₁ i)⁻¹+scalarShift ν) _ ?_ ?_ ?_ ht f hf
  · intro s hs u hu
    exact UV.ExpandedRadialOperator.realRadialResolvent_nonnegative hc b₀ e₀ he₀ hs u hu
  · intro s hs u hu
    exact shiftedResolvent_nonnegative hν b₁ e₁ he₁ (scalarShift_nonnegative ν) hs u hu
  · intro s hs u hu
    exact shifted_resolvent_scalar_order hν hc hcharge b₀ e₀ he₀ b₁ e₁ he₁ hs u hu

/-- Exact actual-operator domination at every fixed positive charge.
The coefficient c of the scalar Green kernel is related to the physical
charge by 3c=ν; one may take c=ν/3. -/
theorem actual_heat_scalar_domination {ι κ : Type*} {ν c t : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hcharge : 3*c = ν)
    (b₀ : HilbertBasis ι ℝ RealRadialL2) (e₀ : ι → ℝ)
    (he₀ : ∀ i, UV.CollarEigenmode.greenOperator hc (b₀ i) = e₀ i • b₀ i)
    (b₁ : HilbertBasis κ ℝ RealRadialL2) (e₁ : κ → ℝ)
    (he₁ : ∀ i, greenOperator hν (b₁ i) = e₁ i • b₁ i)
    (ht : 0 < t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    ∀ᵐ r ∂radialMeasure, 0 ≤ realHeat hν b₁ e₁ he₁ t f r ∧
      realHeat hν b₁ e₁ he₁ t f r ≤ exp (t*scalarShift ν) * realRadialHeat hc b₀ e₀ he₀ t f r := by
  have horder := shifted_heat_scalar_order hν hc hcharge b₀ e₀ he₀ b₁ e₁ he₁ ht f hf
  rw [shiftedHeat_eq hν b₁ e₁ he₁ (scalarShift_nonnegative ν) ht.le] at horder
  have hcancel : exp (t*scalarShift ν)*exp (-(t*scalarShift ν)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  filter_upwards [horder, realHeat_nonnegative hν b₁ e₁ he₁ ht f hf,
    Lp.coeFn_sub (realRadialHeat hc b₀ e₀ he₀ t f)
      (exp (-(t*scalarShift ν)) • realHeat hν b₁ e₁ he₁ t f),
    Lp.coeFn_smul (exp (-(t*scalarShift ν))) (realHeat hν b₁ e₁ he₁ t f)]
    with r hr hp hsub hs
  refine ⟨hp, ?_⟩
  rw [hsub, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul] at hr
  have h := mul_nonneg (exp_pos (t*scalarShift ν)).le hr
  rw [mul_sub, ← mul_assoc, hcancel, one_mul] at h
  exact sub_nonneg.mp h

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin scalar domination audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.scalarShift_nonnegative,
    `UV.NormalSpin.scalar_potential_le_shift,
    `UV.NormalSpin.shifted_resolvent_scalar_continuous_order,
    `UV.NormalSpin.shifted_resolvent_scalar_order,
    `UV.NormalSpin.shifted_heat_scalar_order,
    `UV.NormalSpin.actual_heat_scalar_domination]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin scalar domination root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin scalar domination axiom {dependency}"
  Lean.logInfo m!"Normal spin scalar domination roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin scalar domination namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin scalar domination transitive axioms: {state.axioms.toList}"
