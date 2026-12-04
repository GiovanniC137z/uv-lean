import UV.CompletionDiracMaxwellOpenGraphs
import UV.CompletionDiracMaxwellPhotonMarks
import Lean.Util.CollectAxioms

/-! The literal bordered Maxwell source with external photon insertions.

The finite normal-parent source has its free endpoint blocks unchanged.
Its external photons belong to the same finite Gaussian law as the
charged interaction. The marked affine determinant theorem expands the
whole source at once, including contractions across all components.
The enlarged compatible photon support gives the identical source under
actual finite Gaussian seeds. No interacting inverse is required.
-/

noncomputable section
open MeasureTheory Matrix
open UV.MarkedRoot.OrderedAction

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β] [DecidableEq β]

def maxwellParentOpenPhotonGraphSum (m L : ℝ) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) : ℂ :=
  maxwellMarkedFiniteDetWick (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z) p η

/-- Exact same-sample expectation of the full closed/open source and
every external photon slot, valid at every complex charge. -/
theorem maxwell_parent_open_photon_graph_identity {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    Integrable (fun ω => maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
      s z R Q * maxwellPhotonWord p η ω) maxwellGaussianMeasure ∧
    (∫ ω, maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
      s z R Q * maxwellPhotonWord p η ω ∂maxwellGaussianMeasure) =
      maxwellParentOpenPhotonGraphSum m L s z R Q p η := by
  have h := maxwell_marked_affine_determinant_wick (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z) p η
  have he : (fun ω => maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
      s z R Q * maxwellPhotonWord p η ω) =ᵐ[maxwellGaussianMeasure]
      (fun ω => (maxwellFiniteAffineMatrix (maxwellParentOpenBase m s R Q)
        (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s z) ω).det *
        maxwellPhotonWord p η ω) := by
    filter_upwards [maxwell_parent_open_matrix_affine hm hL s z R Q] with ω hω
    exact congrArg (fun M => Matrix.det M * maxwellPhotonWord p η ω) hω
  exact ⟨h.1.congr (Filter.EventuallyEq.symm he), (integral_congr_ae he).trans h.2⟩

omit [DecidableEq β] in
/-- The finite photon cutoff retains the carrier differences and every
external mode with its negative. Hence it preserves the entire literal
bordered source, with all endpoint blocks and photon insertions. -/
theorem maxwell_parent_open_photon_compatible_ae_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ z : ℂ,
      maxwellParentBorderedCutoff hm L
        (maxwellGaussianSeedFinite L
          (maxwellRawModeCutoff (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)) ω)
        s z R Q *
        (∏ b, maxwellTransverseCoefficientMap L (p b) (η b)
          (maxwellGaussianSeedFinite L
            (maxwellRawModeCutoff (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)) ω)) =
      maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω) s z R Q *
        maxwellPhotonWord p η ω := by
  filter_upwards [maxwell_compatible_photon_cutoff_matrix_ae_eq hm hL
    (maxwellFullSpinCutoff s) (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)
    (maxwell_marked_photon_modes_symmetric (maxwellFullSpinCutoff s) p)
    (maxwell_marked_photon_modes_cover (maxwellFullSpinCutoff s) p)] with ω hω
  intro z
  rw [maxwell_finite_seed_photon_word L p η _
    (maxwell_marked_photon_modes_symmetric (maxwellFullSpinCutoff s) p)
    (maxwell_marked_photon_modes_external (maxwellFullSpinCutoff s) p)]
  unfold maxwellParentBorderedCutoff
  rw [hω]

theorem maxwell_parent_open_photon_compatible_graph_identity {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    let u := maxwellRawModeCutoff (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)
    Integrable (fun ω =>
      maxwellParentBorderedCutoff hm L (maxwellGaussianSeedFinite L u ω) s z R Q *
        ∏ b, maxwellTransverseCoefficientMap L (p b) (η b)
          (maxwellGaussianSeedFinite L u ω)) maxwellGaussianMeasure ∧
    (∫ ω, maxwellParentBorderedCutoff hm L (maxwellGaussianSeedFinite L u ω) s z R Q *
      ∏ b, maxwellTransverseCoefficientMap L (p b) (η b)
        (maxwellGaussianSeedFinite L u ω) ∂maxwellGaussianMeasure) =
      maxwellParentOpenPhotonGraphSum m L s z R Q p η := by
  dsimp only
  have h := maxwell_parent_open_photon_graph_identity hm hL s z R Q p η
  have he := (maxwell_parent_open_photon_compatible_ae_eq hm hL s R Q p η).mono
    (fun _ hω => hω z)
  exact ⟨h.1.congr (Filter.EventuallyEq.symm he), (integral_congr_ae he).trans h.2⟩

/-- At zero charge all charged paths are free, but the same source
still contains the complete ordinary external-photon Wick value. -/
theorem maxwell_parent_open_photon_graph_zero {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    maxwellParentOpenPhotonGraphSum m L s 0 R Q p η =
      (R * maxwellParentFreeInverse m s * Q).det *
        pairingSum (fun i j : β => maxwellWickCovariance (p i) (p j) (η i) (η j))
          (Finset.univ.toList : List β) := by
  rw [← (maxwell_parent_open_photon_graph_identity hm hL s 0 R Q p η).2]
  simp_rw [maxwell_parent_open_zero]
  rw [integral_const_mul]
  congr 1
  simpa only [maxwellPhotonWord, maxwellWickCovariance, Finset.prod_map_toList] using
    (maxwell_gaussian_coefficient_word_wick p η (Finset.univ.toList : List β)).2

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Open photon source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_parent_open_photon_graph_identity,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_compatible_ae_eq,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_compatible_graph_identity,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_graph_zero]
  for name in roots do
    unless env.contains name do throwError "Missing open photon source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved open photon source axiom {dependency}"
  Lean.logInfo m!"Open photon source roots passed: {roots.size}"
  Lean.logInfo m!"Open photon source namespace audit passed: {names.length}"
  Lean.logInfo m!"Open photon source transitive axioms: {state.axioms.toList}"
