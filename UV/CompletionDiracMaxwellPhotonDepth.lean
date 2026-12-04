import UV.CompletionDiracMaxwellPhotonCoefficients
import Lean.Util.CollectAxioms

/-! One common depth average for fixed-order external-photon coefficients.

The closed permutation incidence is the literal zero-charged-endpoint
specialization of the complete marked graph construction. Its existing
absolute routing bound, continuity and dominated convergence theorem
therefore apply directly. The whole finite sum over spin, permutation,
polarization and joint positional pairings is then integrated under one
common positive-depth law. The derivative identities at positive depth
identify these graph coefficients with the actual marked source.

Only a fixed coupling order is asserted. No analyticity of the complete
depth-averaged partition is inferred from polynomial inverse moments.
-/

noncomputable section
open MeasureTheory Filter Set Matrix
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

variable {β : Type*} [Fintype β]

omit [Fintype β] in
theorem maxwell_photon_closed_tuple_shared_depth {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' q,
      ENNReal.ofReal ‖maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P‖ ∂ν) < ⊤ := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_tuple_shared_depth hm (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P ν moment

omit [Fintype β] in
theorem maxwell_photon_closed_graph_cutoff_depth_integrable {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (fun L => ∑ q ∈ maxwellMatterTupleCutoff n s,
      maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P) (Ioi 0) ν := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_cutoff_depth_integrable hm (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P ν moment s

omit [Fintype β] in
theorem maxwell_photon_closed_graph_depth_integrable {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (fun L => ∑' q,
      maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P) (Ioi 0) ν := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_depth_integrable hm (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P ν moment

omit [Fintype β] in
theorem maxwell_photon_closed_graph_cutoff_depth_tendsto {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (P : List ((Fin n ⊕ β) × (Fin n ⊕ β))) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ q ∈ maxwellMatterTupleCutoff n s,
        maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), ∑' q,
        maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P ∂ν)) := by
  simpa only [maxwell_photon_closed_incidence_amplitude] using
    maxwell_marked_graph_cutoff_depth_tendsto hm (maxwellPhotonClosedIncidence σ)
      ((Equiv.Perm.sign σ : ℤ) : ℂ) (fun i => a (σ i)) a μ ep em P ν moment

private theorem photon_integrable_list_map_sum {α Ω : Type*} [MeasurableSpace Ω]
    (l : List α) (f : α → Ω → ℂ) (ν : Measure Ω)
    (hf : ∀ i ∈ l, Integrable (f i) ν) :
    Integrable (fun x => (l.map fun i => f i x).sum) ν := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (integrable_zero Ω ℂ ν : Integrable (fun _ : Ω => (0 : ℂ)) ν)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem photon_integral_list_map_sum {α Ω : Type*} [MeasurableSpace Ω]
    (l : List α) (f : α → Ω → ℂ) (ν : Measure Ω)
    (hf : ∀ i ∈ l, Integrable (f i) ν) :
    (∫ x, (l.map fun i => f i x).sum ∂ν) =
      (l.map fun i => ∫ x, f i x ∂ν).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, integral_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf a List.mem_cons_self)
      (photon_integrable_list_map_sum l f ν (fun i hi => hf i (List.mem_cons_of_mem a hi)))]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

private theorem photon_integrable_combination (n : ℕ) (ν : Measure ℝ)
    (F : (Fin n → Fin 4) → Equiv.Perm (Fin n) → (Fin n → Fin 4) →
      List ((Fin n ⊕ β) × (Fin n ⊕ β)) → ℝ → ℂ)
    (hF : ∀ a σ μ P, Integrable (F a σ μ P) ν) :
    Integrable (fun L => ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n),
      ∑ μ : Fin n → Fin 4,
        ((maxwellPhotonClosedPairings β n).map fun P => F a σ μ P L).sum) ν := by
  exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun σ _ =>
    integrable_finset_sum _ (fun μ _ => photon_integrable_list_map_sum _ _ ν
      (fun P _ => hF a σ μ P))))

private theorem photon_integral_combination (n : ℕ) (ν : Measure ℝ)
    (F : (Fin n → Fin 4) → Equiv.Perm (Fin n) → (Fin n → Fin 4) →
      List ((Fin n ⊕ β) × (Fin n ⊕ β)) → ℝ → ℂ)
    (hF : ∀ a σ μ P, Integrable (F a σ μ P) ν) :
    (∫ L, ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
      ((maxwellPhotonClosedPairings β n).map fun P => F a σ μ P L).sum ∂ν) =
      ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
        ((maxwellPhotonClosedPairings β n).map fun P => ∫ L, F a σ μ P L ∂ν).sum := by
  classical
  have hμ a σ μ := photon_integrable_list_map_sum (maxwellPhotonClosedPairings β n)
    (F a σ μ) ν (fun P _ => hF a σ μ P)
  have hσ a σ := integrable_finset_sum (Finset.univ : Finset (Fin n → Fin 4))
    (fun μ _ => hμ a σ μ)
  have ha a := integrable_finset_sum (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ _ => hσ a σ)
  rw [integral_finset_sum _ (fun a _ => ha a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun σ _ => hσ a σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun μ _ => hμ a σ μ)]
  apply Finset.sum_congr rfl
  intro μ _
  exact photon_integral_list_map_sum _ _ ν (fun P _ => hF a σ μ P)

/-- The complete fixed-order marked graph coefficient has a common
depth integral under the same order-3n inverse-moment condition. -/
theorem maxwell_photon_closed_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellPhotonClosedGraphCoefficient m L ep em n) (Ioi 0) ν := by
  have h := (photon_integrable_combination n (ν.restrict (Ioi 0))
    (fun a σ μ P L => ∑' q, maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P)
    (fun a σ μ P => maxwell_photon_closed_graph_depth_integrable
      hm a μ σ ep em P ν moment)).const_mul (Complex.I ^ n * (n.factorial : ℂ)⁻¹)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_photon_closed_coefficient_expansion hm hL ep em n).symm

theorem maxwell_photon_closed_coefficient_cutoff_depth_integrable {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (fun L =>
      (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n)
      (Ioi 0) ν := by
  simp_rw [maxwell_photon_full_spin_finite_coefficient_expanded]
  exact (photon_integrable_combination n (ν.restrict (Ioi 0)) _
    (fun a σ μ P => maxwell_photon_closed_graph_cutoff_depth_integrable
      hm a μ σ ep em P ν moment s)).const_mul _

/-- Removal of the actual Fourier carrier cutoff commutes with the
single common-depth integral of the whole marked coefficient. -/
theorem maxwell_photon_closed_coefficient_cutoff_depth_tendsto {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), maxwellPhotonClosedGraphCoefficient m L ep em n ∂ν)) := by
  classical
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ),
        (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n ∂ν) =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellPhotonClosedPairings β n).map fun P => ∫ L in Ioi (0 : ℝ),
            ∑ q ∈ maxwellMatterTupleCutoff n s,
              maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P ∂ν).sum := by
    simp_rw [maxwell_photon_full_spin_finite_coefficient_expanded]
    rw [integral_const_mul]
    congr 1
    exact photon_integral_combination n (ν.restrict (Ioi 0)) _
      (fun a σ μ P => maxwell_photon_closed_graph_cutoff_depth_integrable
        hm a μ σ ep em P ν moment s)
  have hfull : (∫ L in Ioi (0 : ℝ), maxwellPhotonClosedGraphCoefficient m L ep em n ∂ν) =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellPhotonClosedPairings β n).map fun P => ∫ L in Ioi (0 : ℝ),
            ∑' q, maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P ∂ν).sum := by
    have he : (fun L => maxwellPhotonClosedGraphCoefficient m L ep em n) =ᵐ[ν.restrict (Ioi 0)]
        fun L => (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
          ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
            ((maxwellPhotonClosedPairings β n).map fun P =>
              ∑' q, maxwellMarkedClosedPairingAmplitude m L q a μ σ ep em P).sum := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      exact maxwell_photon_closed_coefficient_expansion hm hL ep em n
    rw [integral_congr_ae he, integral_const_mul]
    congr 1
    exact photon_integral_combination n (ν.restrict (Ioi 0)) _
      (fun a σ μ P => maxwell_photon_closed_graph_depth_integrable hm a μ σ ep em P ν moment)
  simp only [hfinite, hfull]
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro a _
  apply tendsto_finset_sum
  intro σ _
  apply tendsto_finset_sum
  intro μ _
  apply tendsto_list_sum
  intro P _
  exact maxwell_photon_closed_graph_cutoff_depth_tendsto hm a μ σ ep em P ν moment

/-- Zero extension merely makes the positive-depth Taylor coefficient
a total function of depth for integration. -/
def maxwellPhotonDepthTaylorCoefficient {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    iteratedDeriv n (maxwellDiracPhotonPartition hm hL ep em) 0 / (n.factorial : ℂ)
  else 0

def maxwellPhotonDepthCutoffTaylorCoefficient {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (s : Finset MaxwellMomentum) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    iteratedDeriv n (maxwellDiracPhotonCompatiblePartition hm hL ep em
      (maxwellFullSpinCutoff s)) 0 / (n.factorial : ℂ)
  else 0

theorem maxwell_photon_depth_taylor_eq_graphs {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    maxwellPhotonDepthTaylorCoefficient hm ep em n L =
      maxwellPhotonClosedGraphCoefficient m L ep em n := by
  rw [maxwellPhotonDepthTaylorCoefficient, dif_pos hL]
  exact maxwell_dirac_photon_partition_taylor_eq_closed_graphs hm hL ep em n

theorem maxwell_photon_depth_cutoff_taylor_eq_polynomial {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (n : ℕ) (s : Finset MaxwellMomentum) :
    maxwellPhotonDepthCutoffTaylorCoefficient hm ep em n s L =
      (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n := by
  rw [maxwellPhotonDepthCutoffTaylorCoefficient, dif_pos hL,
    maxwell_dirac_photon_compatible_eq_cutoff hm hL ep em (maxwellFullSpinCutoff s)]
  exact maxwell_dirac_photon_cutoff_taylor_eq_coefficient hm hL ep em _ n

theorem maxwell_photon_source_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (maxwellPhotonDepthTaylorCoefficient hm ep em n) (Ioi 0) ν := by
  apply (maxwell_photon_closed_coefficient_depth_integrable hm ep em n ν moment).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_photon_depth_taylor_eq_graphs hm hL ep em n).symm

theorem maxwell_photon_source_cutoff_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (maxwellPhotonDepthCutoffTaylorCoefficient hm ep em n s) (Ioi 0) ν := by
  apply (maxwell_photon_closed_coefficient_cutoff_depth_integrable hm ep em n ν moment s).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_photon_depth_cutoff_taylor_eq_polynomial hm hL ep em n s).symm

/-- The actual finite compatible photon-and-carrier sources converge
coefficientwise after the one common-depth integration. Their finite
photon support includes the prescribed external modes and their negatives. -/
theorem maxwell_photon_source_coefficient_cutoff_depth_tendsto {m : ℝ} (hm : 0 < m)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellPhotonDepthCutoffTaylorCoefficient hm ep em n s L ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), maxwellPhotonDepthTaylorCoefficient hm ep em n L ∂ν)) := by
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ), maxwellPhotonDepthCutoffTaylorCoefficient hm ep em n s L ∂ν) =
      ∫ L in Ioi (0 : ℝ),
        (maxwellDiracPhotonFiniteGraphPolynomial m L (maxwellFullSpinCutoff s) ep em).coeff n ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_photon_depth_cutoff_taylor_eq_polynomial hm hL ep em n s
  have hfull : (∫ L in Ioi (0 : ℝ), maxwellPhotonDepthTaylorCoefficient hm ep em n L ∂ν) =
      ∫ L in Ioi (0 : ℝ), maxwellPhotonClosedGraphCoefficient m L ep em n ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_photon_depth_taylor_eq_graphs hm hL ep em n
  simp only [hfinite, hfull]
  exact maxwell_photon_closed_coefficient_cutoff_depth_tendsto hm ep em n ν moment

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Photon depth audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_photon_closed_tuple_shared_depth,
    `UV.ExpandedFredholm.maxwell_photon_closed_graph_cutoff_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_closed_graph_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_closed_graph_cutoff_depth_tendsto,
    `UV.ExpandedFredholm.maxwell_photon_closed_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_closed_coefficient_cutoff_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_closed_coefficient_cutoff_depth_tendsto,
    `UV.ExpandedFredholm.maxwell_photon_depth_taylor_eq_graphs,
    `UV.ExpandedFredholm.maxwell_photon_depth_cutoff_taylor_eq_polynomial,
    `UV.ExpandedFredholm.maxwell_photon_source_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_source_cutoff_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_photon_source_coefficient_cutoff_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing photon depth root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved photon depth axiom {dependency}"
  Lean.logInfo m!"Photon depth roots passed: {roots.size}"
  Lean.logInfo m!"Photon depth namespace audit passed: {names.length}"
  Lean.logInfo m!"Photon depth transitive axioms: {state.axioms.toList}"
