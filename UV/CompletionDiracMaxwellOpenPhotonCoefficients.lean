import UV.CompletionDiracMaxwellOpenCoefficients
import UV.CompletionDiracMaxwellOpenPolynomial
import UV.CompletionDiracMaxwellPhotonGraphBounds
import Lean.Util.CollectAxioms

/-! The full mixed closed/open/external-photon coefficient identity.

The already derived finite parent coefficient is decomposed into its
exact assignments. Its external photon word multiplies the entire
assigned source before taking expectation. One enlarged positional Wick
list therefore contains every contraction among closed paths, active
open paths and the external observable. Finite integrability and the
actual expected parent polynomial connect the resulting sum directly
to the physical coefficient.
-/

noncomputable section
open MeasureTheory Matrix

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]

def maxwellOpenAssignedPhotonWick (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ :=
  let N := Fintype.card (MaxwellOpenLineIndex j lengths) +
    Fintype.card (maxwellOpenActivePaths lengths)
  ∑ μ : Fin N → Fin 4,
    ((UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin N ⊕ β)).length
      (Finset.univ.toList : List (Fin N ⊕ β))).map fun P =>
      maxwellMarkedGraphPairingAmplitude (maxwellOpenAssignedIncidence s j lengths left right σ τ)
        m L (maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀)
        (maxwellOpenAssignedOutSpin s j lengths q u left σ τ)
        (maxwellOpenAssignedInSpin s j lengths q u right) μ ep em P
        (maxwellGraphRoutingOfMatter (maxwellOpenAssignedIncidence s j lengths left right σ τ)
          (maxwellOpenAssignedMatter s j lengths q u))).sum

omit [DecidableEq r] in
/-- The actual assigned source and all external photons have one
joint expectation; the components are never averaged separately. -/
theorem maxwell_open_assigned_source_photon_wick {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (σ : Equiv.Perm r) (lengths : r → ℕ)
    (j : ℕ) (q : Fin j → MaxwellParentIndex s) (τ : Equiv.Perm (Fin j))
    (u : ∀ i : maxwellOpenActivePaths lengths, maxwellOpenInternalAssignment s lengths i)
    (K₀ : ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Integrable (fun ω => maxwellOpenAssignedSourceProduct hm L (maxwellGaussianSeed L ω)
      s left right σ lengths j q τ u K₀ * maxwellPhotonWord ep em ω) maxwellGaussianMeasure ∧
    (∫ ω, maxwellOpenAssignedSourceProduct hm L (maxwellGaussianSeed L ω)
      s left right σ lengths j q τ u K₀ * maxwellPhotonWord ep em ω ∂maxwellGaussianMeasure) =
      maxwellOpenAssignedPhotonWick m L s left right σ lengths j q τ u K₀ ep em := by
  have he := (maxwell_open_assigned_incidence_ae hm hL s left right σ lengths j q τ u K₀).mono
    (fun ω hω => congrArg (fun x : ℂ => x * maxwellPhotonWord ep em ω) hω)
  have hw := maxwell_graph_incidence_photon_marked_wick
    (maxwellOpenAssignedIncidence s j lengths left right σ τ) m L
    (maxwellOpenAssignedConstant m s left right σ lengths j τ u K₀)
    (maxwellOpenAssignedMatter s j lengths q u)
    (maxwellOpenAssignedOutSpin s j lengths q u left σ τ)
    (maxwellOpenAssignedInSpin s j lengths q u right) ep em
  exact ⟨hw.1.congr (Filter.EventuallyEq.symm he), (integral_congr_ae he).trans hw.2⟩

def maxwellOpenCoefficientPhotonWickTerm (m L : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (d : MaxwellOpenCoefficientIndex (r := r) s k) : ℂ :=
  match d with
  | ⟨p, σ, lengths, u, q, τ⟩ =>
    maxwellOpenAssignedPhotonWick m L s left right σ lengths.val p.val.1 q τ u
      ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em

theorem maxwell_parent_fixed_open_photon_coefficient_wick {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Integrable (fun ω => (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k *
        maxwellPhotonWord ep em ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k *
        maxwellPhotonWord ep em ω ∂maxwellGaussianMeasure) =
      ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
        maxwellOpenCoefficientPhotonWickTerm m L s left right k ep em d := by
  have hi (d : MaxwellOpenCoefficientIndex (r := r) s k) :
      Integrable (fun ω => maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω)
        s left right k d * maxwellPhotonWord ep em ω) maxwellGaussianMeasure := by
    rcases d with ⟨p, σ, lengths, u, q, τ⟩
    exact (maxwell_open_assigned_source_photon_wick hm hL s left right σ lengths.val
      p.val.1 q τ u ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em).1
  have he (d : MaxwellOpenCoefficientIndex (r := r) s k) :
      (∫ ω, maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω)
        s left right k d * maxwellPhotonWord ep em ω ∂maxwellGaussianMeasure) =
        maxwellOpenCoefficientPhotonWickTerm m L s left right k ep em d := by
    rcases d with ⟨p, σ, lengths, u, q, τ⟩
    exact (maxwell_open_assigned_source_photon_wick hm hL s left right σ lengths.val
      p.val.1 q τ u ((p.val.1.factorial : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) ep em).2
  have hfun : (fun ω => (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right)).coeff k *
        maxwellPhotonWord ep em ω) =
      fun ω => ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
        maxwellOpenCoefficientSourceTerm hm L (maxwellGaussianSeed L ω) s left right k d *
          maxwellPhotonWord ep em ω := by
    funext ω
    rw [maxwell_parent_fixed_open_coefficient_indexed, Finset.sum_mul]
  rw [hfun]
  refine ⟨integrable_finset_sum _ (fun d _ => hi d), ?_⟩
  rw [integral_finset_sum _ (fun d _ => hi d)]
  exact Finset.sum_congr rfl fun d _ => he d

/-- The complete marked graph expansion is the coefficient of the
actual expected finite parent polynomial, not a separate graph model. -/
theorem maxwell_parent_fixed_open_photon_polynomial_coefficient {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellParentIndex s) (k : ℕ)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (maxwellParentOpenPhotonPolynomial m L s
      (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right) ep em).coeff k =
      ∑ d : MaxwellOpenCoefficientIndex (r := r) s k,
        maxwellOpenCoefficientPhotonWickTerm m L s left right k ep em d := by
  exact (maxwell_parent_open_photon_coefficient_integral hm hL s
    (maxwellFixedModeReadout s left) (maxwellFixedModeInjection s right) ep em k).2.symm.trans
      (maxwell_parent_fixed_open_photon_coefficient_wick hm hL s left right k ep em).2

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Mixed open photon coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_open_assigned_source_photon_wick,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_photon_coefficient_wick,
    `UV.ExpandedFredholm.maxwell_parent_fixed_open_photon_polynomial_coefficient]
  for name in roots do
    unless env.contains name do throwError "Missing mixed open photon coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved mixed open photon coefficient axiom {dependency}"
  Lean.logInfo m!"Mixed open photon coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Mixed open photon coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Mixed open photon coefficient transitive axioms: {state.axioms.toList}"
