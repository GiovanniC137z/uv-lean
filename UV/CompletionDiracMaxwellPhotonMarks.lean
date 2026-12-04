import UV.CompletionDiracMaxwellGraphBounds
import UV.CompletionDiracMaxwellJointCutoff
import Mathlib.LinearAlgebra.Matrix.Block
import Lean.Util.CollectAxioms

/-! Fixed external photon modes in the actual finite Maxwell source.

External Fourier coefficients are inserted in the same Gaussian law as
the charged vertices. Every Wick expansion uses the entire union of
slots, so contractions between the external and interacting factors are
retained. A block-diagonal enlargement of the literal affine matrix
identifies the marked determinant with the existing finite Gaussian
determinant theorem, without multiplying separate expectations.
-/

noncomputable section
open MeasureTheory Matrix
open UV.MarkedRoot.OrderedAction
open scoped Topology

namespace UV.ExpandedFredholm

def maxwellPhotonWord {β : Type*} [Fintype β]
    (p : β → MaxwellMomentum) (μ : β → Fin 4) (ω : MaxwellGaussianSample) : ℂ :=
  ∏ b, maxwellGaussianCoefficient (p b) (μ b) ω

def maxwellExternalPhotonModes {β : Type*} [Fintype β]
    (p : β → MaxwellMomentum) : Finset MaxwellMomentum :=
  Finset.univ.image p ∪ Finset.univ.image (fun b => -p b)

def maxwellMarkedPhotonModes {β : Type*} [Fintype β]
    (s : Finset (MaxwellMomentum × Fin 4)) (p : β → MaxwellMomentum) :
    Finset MaxwellMomentum :=
  maxwellCompatiblePhotonModes s ∪ maxwellExternalPhotonModes p

theorem maxwell_external_photon_modes_symmetric {β : Type*} [Fintype β]
    (p : β → MaxwellMomentum) (q : MaxwellMomentum) :
    q ∈ maxwellExternalPhotonModes p ↔ -q ∈ maxwellExternalPhotonModes p := by
  have hn (r : MaxwellMomentum) (hr : r ∈ maxwellExternalPhotonModes p) :
      -r ∈ maxwellExternalPhotonModes p := by
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
      simpa only [neg_neg] using Finset.mem_union.mpr
        (Or.inl (Finset.mem_image_of_mem p (Finset.mem_univ b)))
  exact ⟨hn q, fun h => by simpa only [neg_neg] using hn (-q) h⟩

theorem maxwell_marked_photon_modes_symmetric {β : Type*} [Fintype β]
    (s : Finset (MaxwellMomentum × Fin 4)) (p : β → MaxwellMomentum)
    (q : MaxwellMomentum) :
    q ∈ maxwellMarkedPhotonModes s p ↔ -q ∈ maxwellMarkedPhotonModes s p := by
  simp only [maxwellMarkedPhotonModes, Finset.mem_union]
  exact or_congr (maxwell_compatible_photon_modes_symmetric s q)
    (maxwell_external_photon_modes_symmetric p q)

theorem maxwell_marked_photon_modes_cover {β : Type*} [Fintype β]
    (s : Finset (MaxwellMomentum × Fin 4)) (p : β → MaxwellMomentum) (i j : s) :
    i.val.1 - j.val.1 ∈ maxwellMarkedPhotonModes s p :=
  Finset.mem_union.mpr (Or.inl (maxwell_compatible_photon_modes_cover s i j))

theorem maxwell_marked_photon_modes_external {β : Type*} [Fintype β]
    (s : Finset (MaxwellMomentum × Fin 4)) (p : β → MaxwellMomentum) (b : β) :
    p b ∈ maxwellMarkedPhotonModes s p :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
    (Or.inl (Finset.mem_image_of_mem p (Finset.mem_univ b)))))

/-- The finite Gaussian seed retains the literal fixed external field
when both conjugate modes and all its polarization/quadrature slots are
included. No new photon smoothing is introduced. -/
theorem maxwell_finite_seed_photon_word {β : Type*} [Fintype β]
    (L : ℝ) (p : β → MaxwellMomentum) (μ : β → Fin 4)
    (u : Finset MaxwellMomentum) (hu : ∀ q, q ∈ u ↔ -q ∈ u)
    (hp : ∀ b, p b ∈ u) (ω : MaxwellGaussianSample) :
    (∏ b, maxwellTransverseCoefficientMap L (p b) (μ b)
      (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω)) =
      maxwellPhotonWord p μ ω := by
  apply Finset.prod_congr rfl
  intro b _
  rw [maxwell_gaussian_seed_finite_transverse_coordinate L u hu, if_pos (hp b)]

theorem maxwell_marked_compatible_source_ae_eq {β : Type*} [Fintype β]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4))
    (p : β → MaxwellMomentum) (μ : β → Fin 4) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ z : ℂ,
      maxwellDiracCutoffDet hm L
        (maxwellGaussianSeedFinite L (maxwellRawModeCutoff (maxwellMarkedPhotonModes s p)) ω) s z *
        (∏ b, maxwellTransverseCoefficientMap L (p b) (μ b)
          (maxwellGaussianSeedFinite L (maxwellRawModeCutoff (maxwellMarkedPhotonModes s p)) ω)) =
      maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z * maxwellPhotonWord p μ ω := by
  filter_upwards [maxwell_compatible_photon_cutoff_det_ae_eq hm hL s
    (maxwellMarkedPhotonModes s p) (maxwell_marked_photon_modes_symmetric s p)
    (maxwell_marked_photon_modes_cover s p)] with ω hω
  intro z
  rw [hω z, maxwell_finite_seed_photon_word L p μ _
    (maxwell_marked_photon_modes_symmetric s p) (maxwell_marked_photon_modes_external s p)]

def maxwellMarkedVertexWick {α β : Type*} [Fintype α] [Fintype β]
    (p : α → MaxwellMomentum) (c : α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) : ℂ := by
  classical
  exact ∑ μ : α → Fin 4, (∏ i, c i (μ i)) *
    pairingSum (fun i j : α ⊕ β =>
      maxwellWickCovariance
        (Sum.elim p externalMomentum i) (Sum.elim p externalMomentum j)
        (Sum.elim μ externalPolarization i) (Sum.elim μ externalPolarization j))
      (Finset.univ.toList : List (α ⊕ β))

/-- The finite vertex product and every fixed photon insertion are
expanded in one common Wick word. Coincident external modes are allowed. -/
theorem maxwell_marked_vertex_product_wick {α β : Type*} [Fintype α] [Fintype β]
    (p : α → MaxwellMomentum) (c : α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) :
    Integrable (fun ω => (∏ i, maxwellFiniteVertex p c ω i) *
      maxwellPhotonWord externalMomentum externalPolarization ω) maxwellGaussianMeasure ∧
    (∫ ω, (∏ i, maxwellFiniteVertex p c ω i) *
      maxwellPhotonWord externalMomentum externalPolarization ω ∂maxwellGaussianMeasure) =
      maxwellMarkedVertexWick p c externalMomentum externalPolarization := by
  classical
  have hw (μ : α → Fin 4) :
      Integrable (fun ω => (∏ i, maxwellGaussianCoefficient (p i) (μ i) ω) *
        maxwellPhotonWord externalMomentum externalPolarization ω) maxwellGaussianMeasure ∧
      (∫ ω, (∏ i, maxwellGaussianCoefficient (p i) (μ i) ω) *
        maxwellPhotonWord externalMomentum externalPolarization ω ∂maxwellGaussianMeasure) =
        pairingSum (fun i j : α ⊕ β =>
          maxwellWickCovariance
            (Sum.elim p externalMomentum i) (Sum.elim p externalMomentum j)
            (Sum.elim μ externalPolarization i) (Sum.elim μ externalPolarization j))
          (Finset.univ.toList : List (α ⊕ β)) := by
    simpa only [Finset.prod_map_toList, Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr, maxwellPhotonWord, maxwellWickCovariance] using
      maxwell_gaussian_coefficient_word_wick (Sum.elim p externalMomentum)
        (Sum.elim μ externalPolarization) (Finset.univ.toList : List (α ⊕ β))
  let f := fun (μ : α → Fin 4) (ω : MaxwellGaussianSample) =>
    (∏ i, c i (μ i)) * ((∏ i, maxwellGaussianCoefficient (p i) (μ i) ω) *
      maxwellPhotonWord externalMomentum externalPolarization ω)
  have hi (μ : α → Fin 4) : Integrable (f μ) maxwellGaussianMeasure :=
    (hw μ).1.const_mul _
  have he : (fun ω => (∏ i, maxwellFiniteVertex p c ω i) *
      maxwellPhotonWord externalMomentum externalPolarization ω) =
      fun ω => ∑ μ : α → Fin 4, f μ ω := by
    funext ω
    simp only [maxwellFiniteVertex, Fintype.prod_sum, Finset.prod_mul_distrib,
      Finset.sum_mul, f, mul_assoc]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun μ _ => hi μ), ?_⟩
  rw [integral_finset_sum _ (fun μ _ => hi μ)]
  exact Finset.sum_congr rfl fun μ _ =>
    (integral_const_mul _ _).trans (congrArg (_ * ·) (hw μ).2)

def maxwellMarkedAffineBase {α β : Type*} (B : Matrix α α ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks B 0 0 0

def maxwellMarkedAffineMomentum {α β : Type*}
    (p : α → α → MaxwellMomentum) (externalMomentum : β → MaxwellMomentum) :
    (α ⊕ β) → (α ⊕ β) → MaxwellMomentum
  | .inl i, .inl j => p i j
  | .inr b, .inr _ => externalMomentum b
  | _, _ => 0

def maxwellMarkedAffineCoefficient {α β : Type*} [DecidableEq β]
    (c : α → α → Fin 4 → ℂ) (externalPolarization : β → Fin 4) :
    (α ⊕ β) → (α ⊕ β) → Fin 4 → ℂ
  | .inl i, .inl j, μ => c i j μ
  | .inr b, .inr d, μ => if b = d ∧ μ = externalPolarization b then 1 else 0
  | _, _, _ => 0

theorem maxwell_marked_affine_matrix {α β : Type*} [DecidableEq β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4)
    (ω : MaxwellGaussianSample) :
    maxwellFiniteAffineMatrix (maxwellMarkedAffineBase (β := β) B)
      (maxwellMarkedAffineMomentum p externalMomentum)
      (maxwellMarkedAffineCoefficient c externalPolarization) ω =
      Matrix.fromBlocks (maxwellFiniteAffineMatrix B p c ω) 0 0
        (Matrix.diagonal (fun b => maxwellGaussianCoefficient
          (externalMomentum b) (externalPolarization b) ω)) := by
  classical
  ext i j
  rcases i with i | b <;> rcases j with j | d
  · rfl
  · simp [maxwellFiniteAffineMatrix, maxwellFiniteVertex, maxwellMarkedAffineBase,
      maxwellMarkedAffineMomentum, maxwellMarkedAffineCoefficient]
  · simp [maxwellFiniteAffineMatrix, maxwellFiniteVertex, maxwellMarkedAffineBase,
      maxwellMarkedAffineMomentum, maxwellMarkedAffineCoefficient]
  · by_cases h : b = d
    · subst d
      simp [maxwellFiniteAffineMatrix, maxwellFiniteVertex, maxwellMarkedAffineBase,
        maxwellMarkedAffineMomentum, maxwellMarkedAffineCoefficient]
    · simp [maxwellFiniteAffineMatrix, maxwellFiniteVertex, maxwellMarkedAffineBase,
        maxwellMarkedAffineMomentum, maxwellMarkedAffineCoefficient, h]

theorem maxwell_marked_affine_determinant {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4)
    (ω : MaxwellGaussianSample) :
    (maxwellFiniteAffineMatrix (maxwellMarkedAffineBase (β := β) B)
      (maxwellMarkedAffineMomentum p externalMomentum)
      (maxwellMarkedAffineCoefficient c externalPolarization) ω).det =
      (maxwellFiniteAffineMatrix B p c ω).det *
        maxwellPhotonWord externalMomentum externalPolarization ω := by
  rw [maxwell_marked_affine_matrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  rfl

def maxwellMarkedFiniteDetWick {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) : ℂ :=
  maxwellFiniteDetWick (maxwellMarkedAffineBase (β := β) B)
    (maxwellMarkedAffineMomentum p externalMomentum)
    (maxwellMarkedAffineCoefficient c externalPolarization)

/-- Marking a finite determinant is an actual single Gaussian integral,
including every mixed photon contraction with the inserted observables. -/
theorem maxwell_marked_affine_determinant_wick {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) :
    Integrable (fun ω => (maxwellFiniteAffineMatrix B p c ω).det *
      maxwellPhotonWord externalMomentum externalPolarization ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellFiniteAffineMatrix B p c ω).det *
      maxwellPhotonWord externalMomentum externalPolarization ω ∂maxwellGaussianMeasure) =
      maxwellMarkedFiniteDetWick B p c externalMomentum externalPolarization := by
  simpa only [maxwell_marked_affine_determinant, maxwellMarkedFiniteDetWick] using
    maxwell_finite_affine_determinant_wick (maxwellMarkedAffineBase (β := β) B)
      (maxwellMarkedAffineMomentum p externalMomentum)
      (maxwellMarkedAffineCoefficient c externalPolarization)

def maxwellDiracMarkedFiniteGraphSum {β : Type*} [Fintype β] [DecidableEq β]
    (m L : ℝ) (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) : ℂ :=
  maxwellMarkedFiniteDetWick (1 : Matrix s s ℂ)
    (fun i j : s => i.val.1 - j.val.1)
    (fun i j : s => fun μ => (Complex.I * z) * maxwellDiracVertexCoefficient m L i j μ)
    externalMomentum externalPolarization

/-- Literal finite Maxwell partition with fixed external photons. The
charged compression and the external fields use the same actual sample. -/
theorem maxwell_dirac_marked_finite_graph_identity {β : Type*} [Fintype β] [DecidableEq β]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ)
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4) :
    Integrable (fun ω => maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z *
      maxwellPhotonWord externalMomentum externalPolarization ω) maxwellGaussianMeasure ∧
    (∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z *
      maxwellPhotonWord externalMomentum externalPolarization ω ∂maxwellGaussianMeasure) =
      maxwellDiracMarkedFiniteGraphSum m L s z externalMomentum externalPolarization := by
  let p := fun i j : s => i.val.1 - j.val.1
  let c := fun i j : s => fun μ => (Complex.I * z) * maxwellDiracVertexCoefficient m L i j μ
  have h := maxwell_marked_affine_determinant_wick (1 : Matrix s s ℂ) p c
    externalMomentum externalPolarization
  have he : (fun ω => maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z *
      maxwellPhotonWord externalMomentum externalPolarization ω) =ᵐ[maxwellGaussianMeasure]
      (fun ω => (maxwellFiniteAffineMatrix (1 : Matrix s s ℂ) p c ω).det *
        maxwellPhotonWord externalMomentum externalPolarization ω) := by
    filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
    congr 1
    unfold maxwellDiracCutoffDet
    congr 1
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      maxwell_dirac_cutoff_matrix_apply hm hL]
    simp only [maxwellFiniteAffineMatrix, maxwellFiniteVertex, c, p,
      maxwellDiracVertexCoefficient, hω, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro μ _
    ring
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

def maxwellMarkedClosedPairingAmplitude {n : ℕ} {β : Type*}
    (m L : ℝ) (q : Fin n → MaxwellMomentum) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4) (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) : ℂ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i) (μ i)) *
    (P.map fun e => maxwellWickCovariance
      (Sum.elim (fun i => q (σ i) - q i) externalMomentum e.1)
      (Sum.elim (fun i => q (σ i) - q i) externalMomentum e.2)
      (Sum.elim μ externalPolarization e.1) (Sum.elim μ externalPolarization e.2)).prod

/-- Fixed external photon slots introduce no new independent charged
momentum directions. Their covariance factors obey the same bound. -/
theorem maxwell_marked_closed_pairing_amplitude_bound {n : ℕ} {β : Type*}
    {m : ℝ} (hm : 0 < m) (L : ℝ) (q : Fin n → MaxwellMomentum)
    (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (externalMomentum : β → MaxwellMomentum) (externalPolarization : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) :
    ‖maxwellMarkedClosedPairingAmplitude m L q a μ σ externalMomentum externalPolarization P‖ ≤
      2 ^ P.length * ∏ i, UV.ChargedDirichlet.lineWeight m L (q i) := by
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ‖(P.map fun e => maxwellWickCovariance
      (Sum.elim (fun i => q (σ i) - q i) externalMomentum e.1)
      (Sum.elim (fun i => q (σ i) - q i) externalMomentum e.2)
      (Sum.elim μ externalPolarization e.1) (Sum.elim μ externalPolarization e.2)).prod‖ ≤
      (2 : ℝ) ^ P.length := by
    induction P with
    | nil => simp
    | cons e P ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul (maxwell_wick_covariance_bound _ _ _ _) ih
        (norm_nonneg _) (by norm_num)
  rw [maxwellMarkedClosedPairingAmplitude, norm_mul, norm_mul, hsign, one_mul]
  exact (mul_le_mul (maxwell_vertex_cycle_product_bound hm L q a μ σ) hp
    (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
      UV.ChargedDirichlet.lineWeight_nonnegative _ _ _)).trans_eq (mul_comm _ _)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "External photon-mark audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_external_photon_modes_symmetric,
    `UV.ExpandedFredholm.maxwell_marked_photon_modes_symmetric,
    `UV.ExpandedFredholm.maxwell_marked_photon_modes_cover,
    `UV.ExpandedFredholm.maxwell_marked_photon_modes_external,
    `UV.ExpandedFredholm.maxwell_finite_seed_photon_word,
    `UV.ExpandedFredholm.maxwell_marked_compatible_source_ae_eq,
    `UV.ExpandedFredholm.maxwell_marked_vertex_product_wick,
    `UV.ExpandedFredholm.maxwell_marked_affine_matrix,
    `UV.ExpandedFredholm.maxwell_marked_affine_determinant,
    `UV.ExpandedFredholm.maxwell_marked_affine_determinant_wick,
    `UV.ExpandedFredholm.maxwell_dirac_marked_finite_graph_identity,
    `UV.ExpandedFredholm.maxwell_marked_closed_pairing_amplitude_bound]
  for name in roots do
    unless env.contains name do throwError "Missing external photon-mark root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved external photon-mark axiom {dependency}"
  Lean.logInfo m!"External photon-mark roots passed: {roots.size}"
  Lean.logInfo m!"External photon-mark namespace audit passed: {names.length}"
  Lean.logInfo m!"External photon-mark transitive axioms: {state.axioms.toList}"
