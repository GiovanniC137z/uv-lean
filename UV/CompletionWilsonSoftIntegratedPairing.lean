import UV.CompletionWilsonSoftSpatialMarks
import UV.WilsonPhotonPreparedPorts
import Lean.Util.CollectAxioms

/-! The connected two-mark identity under the actual joint preparation.

The geometry may include the Haar positions of both visits. A bounded
measurable Fourier/spin coefficient is retained inside that same
geometry integral. All four Gaussian observations use the same two
copies of the isonormal source, and the internal-interval pairing is
subtracted with the boundary covariance of that very source. The
proof supplies joint integrability before changing integration order.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

section Prepared

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {d : ℝ} (hd : 0 < d) (g : S → WilsonGeometry) (mg : Measurable g)
variable (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
variable {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
variable {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
variable (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))

include hd mg depth field hZ

/-- The geometry integral includes both visit positions, and can
therefore be the actual double Fourier projection in the exchange
term. The same statement also allows coincident positions. -/
theorem soft_prepared_connected_pair (a b : FourierBoundaryPort)
    (j k : Fin 4) (c e : Bool) (x y : S → Torus) (mx : Measurable x) (my : Measurable y)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let F := fun t : S × PhotonSample × PhotonSample =>
      W t.1 * (((jointPortReadout Z (g t.1) t.2 (.inr a) *
        jointPortReadout Z (g t.1) t.2 (.inr b) -
        jointPortCovariance (g t.1) (.inr a) (.inr b)) *
        (jointPortReadout Z (g t.1) t.2 (.inl (j, c, x t.1)) *
          jointPortReadout Z (g t.1) t.2 (.inl (k, e, y t.1))) : ℝ) : ℂ)
    let G := fun s => W s * ((
      jointPortCovariance (g s) (.inr a) (.inl (j, c, x s)) *
        jointPortCovariance (g s) (.inr b) (.inl (k, e, y s)) +
      jointPortCovariance (g s) (.inr a) (.inl (k, e, y s)) *
        jointPortCovariance (g s) (.inr b) (.inl (j, c, x s)) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ Integrable G μ ∧
      (∫ t, F t ∂μ.prod (ν.prod ν)) = ∫ s, G s ∂μ := by
  intro F G
  let u : PreparedPhotonPort S := .interval j c x mx
  let v : PreparedPhotonPort S := .interval k e y my
  let ports₄ : Fin 4 → PreparedPhotonPort S := ![.boundary a, .boundary b, u, v]
  let ports₂ : Fin 2 → PreparedPhotonPort S := ![u, v]
  let F₄ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, jointPortReadout Z (g t.1) t.2 ((ports₄ i).read t.1) : ℝ) : ℂ)
  let F₂ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, jointPortReadout Z (g t.1) t.2 ((ports₂ i).read t.1) : ℝ) : ℂ)
  let K : ℝ := inner ℝ (boundaryFourierTest a.1 a.2.1 a.2.2)
    (boundaryFourierTest b.1 b.2.1 b.2.2)
  have h₄ : Integrable F₄ (μ.prod (ν.prod ν)) :=
    (prepared_joint_port_wick hd g mg depth field hZ ports₄ W mW cap).1
  have h₂ : Integrable F₂ (μ.prod (ν.prod ν)) :=
    (prepared_joint_port_wick hd g mg depth field hZ ports₂ W mW cap).1
  have eq : F = fun t => F₄ t - (K : ℂ) * F₂ t := by
    funext t
    simp only [F, F₄, F₂, ports₄, ports₂, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ,
      PreparedPhotonPort.read, u, v, joint_boundary_covariance, K]
    push_cast
    ring
  have hF : Integrable F (μ.prod (ν.prod ν)) := by
    rw [eq]
    exact h₄.sub (h₂.const_mul (K : ℂ))
  have hpoint (s : S) : (∫ z, F (s, z) ∂ν.prod ν) = G s := by
    change (∫ z, W s * (((jointPortReadout Z (g s) z (.inr a) *
      jointPortReadout Z (g s) z (.inr b) - jointPortCovariance (g s) (.inr a) (.inr b)) *
      (jointPortReadout Z (g s) z (.inl (j, c, x s)) *
        jointPortReadout Z (g s) z (.inl (k, e, y s))) : ℝ) : ℂ) ∂ν.prod ν) = _
    rw [integral_const_mul, integral_complex_ofReal,
      (soft_connected_boundary_interval_pair field (g s) a b (j, c, x s) (k, e, y s)).2]
  refine ⟨hF, hF.integral_prod_left.congr (.of_forall hpoint), ?_⟩
  rw [integral_prod _ hF]
  exact integral_congr_ae (.of_forall hpoint)

/-- Both surviving contractions have the exact boundary transfer.
The geometry-dependent Fourier and spin coefficient is unchanged. -/
theorem soft_prepared_connected_transfer (a b : FourierBoundaryPort)
    (j k : Fin 4) (c e : Bool) (x y : S → Torus) (mx : Measurable x) (my : Measurable y)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    (∫ t : S × PhotonSample × PhotonSample,
      W t.1 * (((jointPortReadout Z (g t.1) t.2 (.inr a) *
        jointPortReadout Z (g t.1) t.2 (.inr b) -
        jointPortCovariance (g t.1) (.inr a) (.inr b)) *
        (jointPortReadout Z (g t.1) t.2 (.inl (j, c, x t.1)) *
          jointPortReadout Z (g t.1) t.2 (.inl (k, e, y t.1))) : ℝ) : ℂ)
      ∂μ.prod (ν.prod ν)) =
      ∫ s, W s * (((wilsonBoundaryTransfer (g s).1 (modeEnergy a.1) *
          wilsonBoundaryTransfer (g s).1 (modeEnergy b.1)) *
        (softBareBoundaryInterval (g s) a (j, c, x s) *
            softBareBoundaryInterval (g s) b (k, e, y s) +
          softBareBoundaryInterval (g s) a (k, e, y s) *
            softBareBoundaryInterval (g s) b (j, c, x s)) : ℝ) : ℂ) ∂μ := by
  rw [(soft_prepared_connected_pair hd g mg depth field hZ a b j k c e x y mx my W mW cap).2.2]
  apply integral_congr_ae
  filter_upwards with s
  simp only [soft_boundary_interval_transfer]
  push_cast
  ring

/-- The quadratic contact is evaluated twice at one actual interval;
its two mixed pairings give exactly the factor two. -/
theorem soft_prepared_connected_contact (a b : FourierBoundaryPort)
    (j : Fin 4) (c : Bool) (x : S → Torus) (mx : Measurable x)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    (∫ t : S × PhotonSample × PhotonSample,
      W t.1 * (((jointPortReadout Z (g t.1) t.2 (.inr a) *
        jointPortReadout Z (g t.1) t.2 (.inr b) -
        jointPortCovariance (g t.1) (.inr a) (.inr b)) *
        jointPortReadout Z (g t.1) t.2 (.inl (j, c, x t.1)) ^ 2 : ℝ) : ℂ)
      ∂μ.prod (ν.prod ν)) =
      ∫ s, W s * ((2 * (wilsonBoundaryTransfer (g s).1 (modeEnergy a.1) *
          wilsonBoundaryTransfer (g s).1 (modeEnergy b.1)) *
        softBareBoundaryInterval (g s) a (j, c, x s) *
          softBareBoundaryInterval (g s) b (j, c, x s) : ℝ) : ℂ) ∂μ := by
  simpa only [pow_two, two_mul, mul_add, add_mul, mul_assoc] using
    soft_prepared_connected_transfer hd g mg depth field hZ a b j j c c x x mx mx W mW cap

end Prepared

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson integrated connected-pair audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_prepared_connected_pair,
    `UV.WilsonSoft.soft_prepared_connected_transfer,
    `UV.WilsonSoft.soft_prepared_connected_contact]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson integrated connected-pair root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson integrated connected-pair axiom {dependency}"
  Lean.logInfo m!"Wilson integrated connected-pair roots passed: {roots.size}"
  Lean.logInfo m!"Wilson integrated connected-pair namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson integrated connected-pair transitive axioms: {state.axioms.toList}"
