import UV.WilsonPhotonBoundaryWick
import Lean.Util.CollectAxioms

/-! The actual second-order boundary/vacuum subtraction.

The four readouts below belong to the existing joint boundary/visit
Gaussian source. The internal visit covariance cancels against the
same vacuum normalization. Both cross pairings remain, including when
the two visit positions coincide on one Wilson link. The transfer is
factored from the exact mixed covariance, with the transverse Fourier
projection and boundary covariance retained in the remaining factor.
-/

noncomputable section
open MeasureTheory Finset Matrix Filter Set
open scoped Topology ComplexConjugate
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_joint_pair_moment {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : BoundaryIntervalPort) :
    Integrable (fun z => jointPortReadout Z g z a * jointPortReadout Z g z b) (ν.prod ν) ∧
      (∫ z, jointPortReadout Z g z a * jointPortReadout Z g z b ∂ν.prod ν) =
        jointPortCovariance g a b := by
  have lists : wilsonWickPartnerLists 2 = [[(0, 1)]] := by decide
  have hm := boundary_interval_wick field g ![a, b]
  simpa [Fin.prod_univ_succ, lists, CurvatureWick.matchingWeight] using hm

theorem soft_joint_four_moment {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b c d : BoundaryIntervalPort) :
    Integrable (fun z => jointPortReadout Z g z a * jointPortReadout Z g z b *
      jointPortReadout Z g z c * jointPortReadout Z g z d) (ν.prod ν) ∧
      (∫ z, jointPortReadout Z g z a * jointPortReadout Z g z b *
        jointPortReadout Z g z c * jointPortReadout Z g z d ∂ν.prod ν) =
        jointPortCovariance g a b * jointPortCovariance g c d +
          jointPortCovariance g a c * jointPortCovariance g b d +
          jointPortCovariance g a d * jointPortCovariance g b c := by
  have lists : wilsonWickPartnerLists 4 =
      [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]] := by decide
  have hm := boundary_interval_wick field g ![a, b, c, d]
  simpa [Fin.prod_univ_succ, lists, CurvatureWick.matchingWeight, mul_assoc, add_assoc] using hm

/-- The subtracted boundary observable has zero expectation under the
same joint source, so a boundary-independent vacuum coefficient drops
out of its normalized second response. -/
theorem soft_boundary_vacuum_subtraction {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort) :
    (∫ z, jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) -
      jointPortCovariance g (.inr a) (.inr b) ∂ν.prod ν) = 0 := by
  rw [integral_sub (soft_joint_pair_moment field g (.inr a) (.inr b)).1 (integrable_const _),
    (soft_joint_pair_moment field g (.inr a) (.inr b)).2]
  simp

/-- At two interval marks the vacuum pairing is removed exactly.
The two boundary-to-interval contractions survive with multiplicity
two when the positions coincide. -/
theorem soft_connected_boundary_interval_pair {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort) (u v : IntervalPort) :
    let F := fun z =>
      (jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) -
        jointPortCovariance g (.inr a) (.inr b)) *
      (jointPortReadout Z g z (.inl u) * jointPortReadout Z g z (.inl v))
    Integrable F (ν.prod ν) ∧ (∫ z, F z ∂ν.prod ν) =
      jointPortCovariance g (.inr a) (.inl u) * jointPortCovariance g (.inr b) (.inl v) +
        jointPortCovariance g (.inr a) (.inl v) * jointPortCovariance g (.inr b) (.inl u) := by
  intro F
  have hfour := soft_joint_four_moment field g (.inr a) (.inr b) (.inl u) (.inl v)
  have htwo := soft_joint_pair_moment field g (.inl u) (.inl v)
  have eq : F = fun z =>
      jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) *
        jointPortReadout Z g z (.inl u) * jointPortReadout Z g z (.inl v) -
      jointPortCovariance g (.inr a) (.inr b) *
        (jointPortReadout Z g z (.inl u) * jointPortReadout Z g z (.inl v)) := by
    funext z
    dsimp only [F]
    ring
  rw [eq]
  refine ⟨hfour.1.sub (htwo.1.const_mul _), ?_⟩
  rw [integral_sub hfour.1 (htwo.1.const_mul _), integral_const_mul, hfour.2, htwo.2]
  ring

def softBareBoundaryMode (g : WilsonGeometry) (p : TorusMode)
    (axis : Fin 4) (c : ℂ) (u : IntervalPort) : ℝ :=
  let t := orientedPortSlot g u
  (conj c * segmentCharacter p u.1 t.2.2.1 t.2.2.2 *
    ((wilsonTransverseEntry (osAxis axis) (osAxis u.1) (wilsonIntegerMomentum p) /
      (2 * modeEnergy p) : ℝ) : ℂ)).re

def softBareBoundaryInterval (g : WilsonGeometry) (a : FourierBoundaryPort)
    (u : IntervalPort) : ℝ :=
  portSign u.2.1 *
    (softBareBoundaryMode g a.1 a.2.1 a.2.2 u +
      softBareBoundaryMode g (-a.1) a.2.1 (conj a.2.2) u)

theorem soft_boundary_mode_transfer (g : WilsonGeometry) (p : TorusMode)
    (axis : Fin 4) (c : ℂ) (u : IntervalPort) :
    boundaryVisitMode g p axis c u =
      wilsonBoundaryTransfer g.1 (modeEnergy p) * softBareBoundaryMode g p axis c u := by
  unfold boundaryVisitMode softBareBoundaryMode
  dsimp only
  rw [← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

theorem soft_boundary_interval_transfer (g : WilsonGeometry)
    (a : FourierBoundaryPort) (u : IntervalPort) :
    jointPortCovariance g (.inr a) (.inl u) =
      wilsonBoundaryTransfer g.1 (modeEnergy a.1) * softBareBoundaryInterval g a u := by
  rw [joint_mixed_covariance, soft_boundary_mode_transfer, soft_boundary_mode_transfer,
    mode_energy_neg]
  unfold softBareBoundaryInterval
  ring

theorem soft_connected_boundary_transfer {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort) (u v : IntervalPort) :
    (∫ z,
      (jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) -
        jointPortCovariance g (.inr a) (.inr b)) *
      (jointPortReadout Z g z (.inl u) * jointPortReadout Z g z (.inl v)) ∂ν.prod ν) =
      (wilsonBoundaryTransfer g.1 (modeEnergy a.1) *
        wilsonBoundaryTransfer g.1 (modeEnergy b.1)) *
      (softBareBoundaryInterval g a u * softBareBoundaryInterval g b v +
        softBareBoundaryInterval g a v * softBareBoundaryInterval g b u) := by
  rw [(soft_connected_boundary_interval_pair field g a b u v).2]
  simp only [soft_boundary_interval_transfer]
  ring

/-- A contact mark is a repeated occurrence, not a distinct covariance
law. Its two mixed pairings give the same transfer product twice. -/
theorem soft_connected_boundary_contact {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort) (u : IntervalPort) :
    (∫ z,
      (jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) -
        jointPortCovariance g (.inr a) (.inr b)) *
      jointPortReadout Z g z (.inl u) ^ 2 ∂ν.prod ν) =
      2 * (wilsonBoundaryTransfer g.1 (modeEnergy a.1) *
        wilsonBoundaryTransfer g.1 (modeEnergy b.1)) *
        softBareBoundaryInterval g a u * softBareBoundaryInterval g b u := by
  simpa only [pow_two, two_mul, mul_add, add_mul, mul_assoc] using
    soft_connected_boundary_transfer field g a b u u

theorem soft_connected_equal_energy_transfer {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsIntervalField ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort)
    (hab : modeEnergy a.1 = modeEnergy b.1) (u v : IntervalPort) :
    (∫ z,
      (jointPortReadout Z g z (.inr a) * jointPortReadout Z g z (.inr b) -
        jointPortCovariance g (.inr a) (.inr b)) *
      (jointPortReadout Z g z (.inl u) * jointPortReadout Z g z (.inl v)) ∂ν.prod ν) =
      wilsonBoundaryTransfer g.1 (modeEnergy a.1) ^ 2 *
      (softBareBoundaryInterval g a u * softBareBoundaryInterval g b v +
        softBareBoundaryInterval g a v * softBareBoundaryInterval g b u) := by
  rw [soft_connected_boundary_transfer field g a b u v, ← hab, pow_two]

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson conditional bulk-pairing audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_joint_pair_moment,
    `UV.WilsonSoft.soft_joint_four_moment,
    `UV.WilsonSoft.soft_boundary_vacuum_subtraction,
    `UV.WilsonSoft.soft_connected_boundary_interval_pair,
    `UV.WilsonSoft.soft_boundary_mode_transfer,
    `UV.WilsonSoft.soft_boundary_interval_transfer,
    `UV.WilsonSoft.soft_connected_boundary_transfer,
    `UV.WilsonSoft.soft_connected_boundary_contact,
    `UV.WilsonSoft.soft_connected_equal_energy_transfer]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson conditional bulk-pairing root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson conditional bulk-pairing axiom {dependency}"
  Lean.logInfo m!"Wilson conditional bulk-pairing roots passed: {roots.size}"
  Lean.logInfo m!"Wilson conditional bulk-pairing namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson conditional bulk-pairing transitive axioms: {state.axioms.toList}"
