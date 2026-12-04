import UV.CompletionNormalSpinSmoothing
import UV.ExpandedRadialOperatorPositive
import UV.ExpandedRadialOperatorTestSpace
import Lean.Util.CollectAxioms

/-! The actual self-adjoint inverse of the spin Green operator.

The kernel inverts the literal differential expression on compact
smooth radial tests. Their already proved density gives injectivity.
The resulting operator has its actual range domain and exact adjoint,
and both endpoint traces are derived. Identifying its form with the
Friedrichs closure remains a separate gate.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialTests radialTestEmbedding
  radialTestRange_orthogonal_eq_bot)
open scoped Topology InnerProductSpace ContDiff

namespace UV.NormalSpin

theorem potential_positive {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    0 < potential ν r := by unfold potential; positivity

theorem dirichlet_homogeneous_unique {ν : ℝ} (hν : 0 < ν) (u g : ℝ → ℝ)
    (hC : ContinuousOn u (Icc 0 1)) (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g (potential ν r*u r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1, u r = 0 :=
  UV.ExpandedRadialOperator.positivePotential_dirichlet_unique (potential ν) u g
    (fun _ hr => potential_positive hν hr.1) hC h₀ h₁ hu hg

def dirichletExpression (ν : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  potential ν r*u r - deriv (deriv u) r

theorem testExpression_continuous (ν : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    Continuous (dirichletExpression ν u) := by
  apply Continuous.sub _ ((contDiff_infty_iff_deriv.mp hu).2.continuous_deriv (by simp))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hs : (0 : ℝ) ∉ tsupport u := fun h => lt_irrefl 0 (hsupp h).1
    have h := notMem_tsupport_iff_eventuallyEq.mp hs
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h] with y hy
    change u y = 0 at hy
    simp [hy]
  · have hp : ContinuousAt (potential ν) x := by unfold potential; fun_prop (disch := positivity)
    exact hp.mul hu.continuous.continuousAt

theorem green_inverse_on_test {ν : ℝ} (hν : 0 < ν) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    greenOperator hν (regularRadial _ (testExpression_continuous ν u hu hsupp)) =
      regularRadial u hu.continuous := by
  let q := dirichletExpression ν u
  have hq : Continuous q := testExpression_continuous ν u hu hsupp
  let f := regularRadial q hq
  let w := greenResponse ν f
  let G := greenGradient ν q
  have hW (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : w x = greenApplied ν q x :=
    greenResponse_at_continuous hν f q hq (regularRadial_coe q hq) hx
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hfirst (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt w (G x) x := by
    apply (green_solves hν q hq hx).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hW y hy
  have hsol := dirichlet_homogeneous_unique hν
    (fun x => w x-u x) (fun x => G x-deriv u x)
    ((greenResponse_continuous hν f).sub hu.continuous).continuousOn
    (by
      change greenResponse ν f 0-u 0 = 0
      rw [(greenResponse_dirichlet ν f).1,
        image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 0 (hsupp h).1), sub_self])
    (by
      change greenResponse ν f 1-u 1 = 0
      rw [(greenResponse_dirichlet ν f).2,
        image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 1 (hsupp h).2), sub_self])
    (fun x hx => (hfirst x hx).sub
      ((hu.differentiable (by simp)).differentiableAt.hasDerivAt))
    (fun x hx => by
      convert (green_solves hν q hq hx).2.sub
        ((hu'.differentiable (by simp)).differentiableAt.hasDerivAt) using 1
      rw [← hW x hx]
      dsimp only [q, dirichletExpression]
      ring)
  apply Lp.ext
  filter_upwards [greenOperator_coe hν f, regularRadial_coe u hu.continuous,
    ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr ht hR
  exact hr.trans ((sub_eq_zero.mp (hsol r ⟨hR.1.le, hR.2⟩)).trans ht.symm)

theorem greenOperator_injective {ν : ℝ} (hν : 0 < ν) :
    Function.Injective (greenOperator hν) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have horth : f ∈ (LinearMap.range radialTestEmbedding)ᗮ := by
    rintro v ⟨u, rfl⟩
    let forcing := regularRadial _
      (testExpression_continuous ν u u.property.1 u.property.2)
    have h := greenOperator_symmetric hν forcing f
    change ⟪greenOperator hν forcing, f⟫_ℝ = ⟪forcing, greenOperator hν f⟫_ℝ at h
    rw [show greenOperator hν forcing = radialTestEmbedding u from
      green_inverse_on_test hν u u.property.1 u.property.2, hf, inner_zero_right] at h
    exact h
  rw [radialTestRange_orthogonal_eq_bot] at horth
  exact horth

def radialOperator {ν : ℝ} (hν : 0 < ν) : RealRadialL2 →ₗ.[ℝ] RealRadialL2 :=
  UV.ExpandedRadialOperator.inverseOperator (greenOperator hν) (greenOperator_injective hν)

theorem radialOperator_domain {ν : ℝ} (hν : 0 < ν) :
    (radialOperator hν).domain = LinearMap.range (greenOperator hν).toLinearMap := rfl

theorem radialOperator_dense_domain {ν : ℝ} (hν : 0 < ν) :
    Dense ((radialOperator hν).domain : Set RealRadialL2) :=
  UV.ExpandedRadialOperator.inverse_domain_dense _ (greenOperator_injective hν)
    (greenOperator_symmetric hν)

theorem radialOperator_selfAdjoint {ν : ℝ} (hν : 0 < ν) :
    IsSelfAdjoint (radialOperator hν) :=
  UV.ExpandedRadialOperator.inverse_selfAdjoint _ (greenOperator_injective hν)
    (greenOperator_symmetric hν)

theorem radialOperator_closed {ν : ℝ} (hν : 0 < ν) : (radialOperator hν).IsClosed :=
  (radialOperator_selfAdjoint hν).isClosed

theorem radialOperator_test_mem {ν : ℝ} (hν : 0 < ν) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    regularRadial u hu.continuous ∈ (radialOperator hν).domain :=
  ⟨regularRadial _ (testExpression_continuous ν u hu hsupp),
    green_inverse_on_test hν u hu hsupp⟩

theorem radialOperator_on_test {ν : ℝ} (hν : 0 < ν) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    radialOperator hν ⟨regularRadial u hu.continuous,
      radialOperator_test_mem hν u hu hsupp⟩ =
      regularRadial (dirichletExpression ν u) (testExpression_continuous ν u hu hsupp) := by
  apply greenOperator_injective hν
  exact (UV.ExpandedRadialOperator.green_inverse (greenOperator hν) (greenOperator_injective hν)
    ⟨_, radialOperator_test_mem hν u hu hsupp⟩).trans (green_inverse_on_test hν u hu hsupp).symm

theorem radialOperator_domain_trace {ν : ℝ} (hν : 0 < ν)
    (u : (radialOperator hν).domain) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧ v 1 = 0 ∧
      ∀ᵐ r ∂radialMeasure, (u : RealRadialL2) r = v r := by
  refine ⟨greenResponse ν (radialOperator hν u), greenResponse_continuous hν _,
    (greenResponse_dirichlet ν _).1, (greenResponse_dirichlet ν _).2, ?_⟩
  have hG : greenOperator hν (radialOperator hν u) = (u : RealRadialL2) :=
    UV.ExpandedRadialOperator.green_inverse (greenOperator hν)
    (greenOperator_injective hν) u
  simpa only [hG] using greenOperator_coe hν (radialOperator hν u)

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin inverse audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.potential_positive,
    `UV.NormalSpin.dirichlet_homogeneous_unique,
    `UV.NormalSpin.testExpression_continuous,
    `UV.NormalSpin.green_inverse_on_test,
    `UV.NormalSpin.greenOperator_injective,
    `UV.NormalSpin.radialOperator_domain,
    `UV.NormalSpin.radialOperator_dense_domain,
    `UV.NormalSpin.radialOperator_selfAdjoint,
    `UV.NormalSpin.radialOperator_closed,
    `UV.NormalSpin.radialOperator_test_mem,
    `UV.NormalSpin.radialOperator_on_test,
    `UV.NormalSpin.radialOperator_domain_trace]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin inverse root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin inverse axiom {dependency}"
  Lean.logInfo m!"Normal spin inverse roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin inverse namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin inverse transitive axioms: {state.axioms.toList}"
