import UV.CompletionDiracMaxwellOpenLimits
import Lean.Util.CollectAxioms

/-! The coupling order fixes the number of interaction vertices.

Zero-length open paths contribute only the free external propagator.
Every other open path contributes one more vertex than internal matter
line, while each closed vertex has one internal matter line. The exact
finite source allocation therefore gives N = k and I ≤ k. Consequently
one near-zero inverse moment of order 3k controls every graph in the
actual coefficient of order k, with one common positive depth.

The external photon slots remain in the same positional Wick list.
These statements concern a fixed coupling order; no analyticity after
depth averaging is inferred from polynomial inverse moments.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

section Cardinalities

variable {r : Type*} [Fintype r]

/-- Removing precisely the zero-length paths preserves the total
interaction order allocated to the open paths. -/
theorem maxwell_open_active_length_sum (lengths : r → ℕ) :
    (∑ i : maxwellOpenActivePaths lengths, lengths i.val) = ∑ i : r, lengths i := by
  classical
  have hz : (∑ i : {i : r // lengths i = 0}, lengths i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact i.property
  have h := Fintype.sum_subtype_add_sum_subtype (fun i : r => lengths i = 0) lengths
  rw [hz, zero_add] at h
  exact h

variable [DecidableEq r]

/-- The antidiagonal and the exact path-length allocation force the
number of charged interaction vertices to equal the coupling order. -/
theorem maxwell_open_layout_vertex_count_eq_order {k : ℕ}
    (d : MaxwellOpenGraphLayout r k) : maxwellOpenLayoutVertexCount d = k := by
  have hl : (∑ i : r, d.2.2.1.val i) = d.1.val.2 :=
    (Finset.mem_finsuppAntidiag.mp d.2.2.1.property).1
  have hp : d.1.val.1 + d.1.val.2 = k :=
    Finset.mem_antidiagonal.mp d.1.property
  calc
    maxwellOpenLayoutVertexCount d =
        Fintype.card (Fin d.1.val.1 ⊕
          (Σ i : maxwellOpenActivePaths d.2.2.1.val, Fin (d.2.2.1.val i.val))) :=
      (maxwell_open_active_incidence_cardinality d.2.2.1.val d.1.val.1).symm
    _ = d.1.val.1 +
        ∑ i : maxwellOpenActivePaths d.2.2.1.val, d.2.2.1.val i.val := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    _ = d.1.val.1 + d.1.val.2 := by rw [maxwell_open_active_length_sum, hl]
    _ = k := hp

/-- Active open paths account for the difference between the vertex
count and the number of freely summed matter momenta. -/
theorem maxwell_open_layout_internal_add_active_eq_order {k : ℕ}
    (d : MaxwellOpenGraphLayout r k) :
    maxwellOpenLayoutInternalCount d +
      Fintype.card (maxwellOpenActivePaths d.2.2.1.val) = k :=
  maxwell_open_layout_vertex_count_eq_order d

theorem maxwell_open_layout_internal_count_le_order {k : ℕ}
    (d : MaxwellOpenGraphLayout r k) : maxwellOpenLayoutInternalCount d ≤ k := by
  have h := maxwell_open_layout_internal_add_active_eq_order d
  omega

/-- The interaction slots and the prescribed photon observables have
their full joint cardinality; the external marks are not contracted
in a separate Gaussian expectation. -/
theorem maxwell_open_layout_joint_slot_count {β : Type*} [Fintype β] {k : ℕ}
    (d : MaxwellOpenGraphLayout r k) :
    Fintype.card (Fin (maxwellOpenLayoutVertexCount d) ⊕ β) = k + Fintype.card β := by
  simp only [Fintype.card_sum, Fintype.card_fin, maxwell_open_layout_vertex_count_eq_order]

end Cardinalities

/-- On (0,1], inverse powers increase with their natural exponent.
The resulting integral comparison requires no finiteness hypothesis
on the measure. -/
theorem maxwell_inverse_nat_moment_mono (ν : Measure ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ a) ∂ν) ≤
      ∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ b) ∂ν := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with L hL
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_right₀ ((one_le_inv₀ hL.1).mpr hL.2) hab

section CommonMoment

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]

/-- A single inverse moment of order 3k supplies the sharp order 3I
required by every graph in the literal coefficient of order k. -/
theorem maxwell_open_order_graph_moment {k : ℕ} (ν : Measure ℝ)
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤)
    (d : MaxwellOpenGraphIndex r β k) :
    (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ (3 * maxwellOpenLayoutInternalCount d.1)) ∂ν) < ⊤ :=
  lt_of_le_of_lt (maxwell_inverse_nat_moment_mono ν
    (Nat.mul_le_mul_left 3 (maxwell_open_layout_internal_count_le_order d.1))) moment

theorem maxwell_open_indexed_graph_order_shared_depth {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) {k : ℕ}
    (d : MaxwellOpenGraphIndex r β k) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' q,
      ENNReal.ofReal ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖ ∂ν) < ⊤ := by
  unfold maxwellExternalOpenIndexedAmplitude
  exact maxwell_marked_graph_tuple_shared_depth hm _ _ _ _ _ _ _ _ ν
    (maxwell_open_order_graph_moment ν moment d)

/-- The whole unrestricted fixed-source coefficient is integrable
under one depth law with the single order-3k inverse moment. -/
theorem maxwell_open_coefficient_order_depth_integrable {m : ℝ} (hm : 0 < m)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellExternalOpenCoefficient m L left right k ep em)
      (Ioi 0) ν :=
  maxwell_open_coefficient_depth_integrable hm left right k ep em ν
    (fun d => maxwell_open_order_graph_moment ν moment d)

theorem maxwell_parent_open_photon_coefficient_order_depth_integrable {m : ℝ}
    (hm : 0 < m) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em)
      (Ioi 0) ν :=
  maxwell_parent_open_photon_coefficient_depth_integrable hm s left right k ep em ν
    (fun d => maxwell_open_order_graph_moment ν moment d)

/-- The actual finite expected parent coefficient has the full
graph coefficient as its depth-averaged cutoff limit. The bound uses
one common inverse moment at its coupling order. -/
theorem maxwell_parent_open_photon_coefficient_order_depth_tendsto {m : ℝ}
    (hm : 0 < m) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        maxwellExternalOpenCoefficient m L left right k ep em ∂ν)) :=
  maxwell_parent_open_photon_coefficient_depth_tendsto hm left right k ep em ν
    (fun d => maxwell_open_order_graph_moment ν moment d)

end CommonMoment
end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open source order-moment audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_active_length_sum,
    `UV.ExpandedFredholm.maxwell_open_layout_vertex_count_eq_order,
    `UV.ExpandedFredholm.maxwell_open_layout_internal_add_active_eq_order,
    `UV.ExpandedFredholm.maxwell_open_layout_internal_count_le_order,
    `UV.ExpandedFredholm.maxwell_open_layout_joint_slot_count,
    `UV.ExpandedFredholm.maxwell_inverse_nat_moment_mono,
    `UV.ExpandedFredholm.maxwell_open_order_graph_moment,
    `UV.ExpandedFredholm.maxwell_open_indexed_graph_order_shared_depth,
    `UV.ExpandedFredholm.maxwell_open_coefficient_order_depth_integrable,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_order_depth_integrable,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_order_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing open source order-moment root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open source order-moment axiom {dependency}"
  Lean.logInfo m!"Open source order-moment roots passed: {roots.size}"
  Lean.logInfo m!"Open source order-moment namespace audit passed: {names.length}"
  Lean.logInfo m!"Open source order-moment transitive axioms: {state.axioms.toList}"
