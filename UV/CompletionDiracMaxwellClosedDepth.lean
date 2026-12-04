import UV.CompletionDiracMaxwellClosedCoefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! The actual closed Wick series under one common positive-depth law.

The existing sharp inverse moment bounds the absolute momentum sum of
each physical graph. Its literal Poisson factors are continuous in depth,
so this gives an integrable dominating function for every finite carrier
cutoff. Dominated convergence removes the cutoff after the common depth
integration. The last statements apply this argument to the entire
finite sum of graphs at one fixed coupling order.

This is coefficientwise. No assertion of entire finite-coupling
dependence after depth averaging is made from polynomial inverse moments.
-/

noncomputable section
open MeasureTheory Filter Matrix Set
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

theorem maxwell_dirac_vertex_continuous_depth (m : ℝ)
    (i j : MaxwellMomentum × Fin 4) (μ : Fin 4) :
    Continuous (fun L : ℝ => maxwellDiracVertexCoefficient m L i j μ) := by
  unfold maxwellDiracVertexCoefficient maxwellPoisson
  fun_prop

theorem maxwell_closed_pairing_continuous_depth {n : ℕ} (m : ℝ)
    (q : Fin n → MaxwellMomentum) (a μ : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) (P : List (Fin n × Fin n)) :
    Continuous (fun L : ℝ => maxwellClosedPairingAmplitude m L q a μ σ P) := by
  unfold maxwellClosedPairingAmplitude
  exact (continuous_const.mul (continuous_finset_prod _ (fun i _ =>
    maxwell_dirac_vertex_continuous_depth m _ _ _))).mul continuous_const

def maxwellClosedGraphDepthBound {n : ℕ} (m L : ℝ)
    (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) : ℝ :=
  (∑' q, ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L q a μ σ P‖).toReal

theorem maxwell_closed_graph_depth_bound_eq_norm_sum {n : ℕ} (m L : ℝ)
    (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) :
    maxwellClosedGraphDepthBound m L a μ σ P =
      ∑' q, ‖maxwellClosedPairingAmplitude m L q a μ σ P‖ := by
  unfold maxwellClosedGraphDepthBound
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)]

theorem maxwell_closed_graph_depth_bound_integrable {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellClosedGraphDepthBound m L a μ σ P) (Ioi 0) ν := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (Measurable.ennreal_tsum (fun q =>
      (maxwell_closed_pairing_continuous_depth m q a μ σ P).norm.measurable.ennreal_ofReal)).aemeasurable
  · exact (maxwell_closed_graph_tuple_shared_depth hm σ a μ P ν moment).ne

theorem maxwell_closed_graph_cutoff_depth_integrable {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤)
    (s : Finset MaxwellMomentum) :
    IntegrableOn (fun L => ∑ q ∈ maxwellMatterTupleCutoff n s,
      maxwellClosedPairingAmplitude m L q a μ σ P) (Ioi 0) ν := by
  apply (maxwell_closed_graph_depth_bound_integrable hm a μ σ P ν moment).mono'
  · exact (continuous_finset_sum _ (fun q _ =>
      maxwell_closed_pairing_continuous_depth m q a μ σ P)).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_closed_graph_depth_bound_eq_norm_sum]
    exact (norm_sum_le _ _).trans
      ((maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P).sum_le_tsum _
        (fun _ _ => norm_nonneg _))

theorem maxwell_closed_graph_depth_integrable {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (fun L => ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P) (Ioi 0) ν := by
  apply (maxwell_closed_graph_depth_bound_integrable hm a μ σ P ν moment).mono'
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset MaxwellMomentum))
      (fun s => (continuous_finset_sum _ (fun q _ =>
        maxwell_closed_pairing_continuous_depth m q a μ σ P)).stronglyMeasurable.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_closed_graph_cutoff_tendsto hm hL σ a μ P
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_closed_graph_depth_bound_eq_norm_sum]
    exact norm_tsum_le_tsum_norm (maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P)

/-- The one common depth average commutes with the actual componentwise
Fourier-cutoff limit. Only the near-zero inverse moment of order 3n is
used; the remainder of the positive depth line uses finite total mass. -/
theorem maxwell_closed_graph_cutoff_depth_tendsto {n : ℕ} {m : ℝ}
    (hm : 0 < m) (a μ : Fin n → Fin 4) (σ : Equiv.Perm (Fin n))
    (P : List (Fin n × Fin n)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      ∑ q ∈ maxwellMatterTupleCutoff n s, maxwellClosedPairingAmplitude m L q a μ σ P ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ),
        ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun L => maxwellClosedGraphDepthBound m L a μ σ P)
  · exact Eventually.of_forall fun s => (continuous_finset_sum _ (fun q _ =>
      maxwell_closed_pairing_continuous_depth m q a μ σ P)).stronglyMeasurable.aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [maxwell_closed_graph_depth_bound_eq_norm_sum]
    exact (norm_sum_le _ _).trans
      ((maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P).sum_le_tsum _
        (fun _ _ => norm_nonneg _))
  · exact maxwell_closed_graph_depth_bound_integrable hm a μ σ P ν moment
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_closed_graph_cutoff_tendsto hm hL σ a μ P

private theorem closed_integrable_list_map_sum {α Ω : Type*} [MeasurableSpace Ω]
    (l : List α) (f : α → Ω → ℂ) (ν : Measure Ω)
    (hf : ∀ i ∈ l, Integrable (f i) ν) :
    Integrable (fun x => (l.map fun i => f i x).sum) ν := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using (integrable_zero Ω ℂ ν : Integrable (fun _ : Ω => (0 : ℂ)) ν)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem closed_integral_list_map_sum {α Ω : Type*} [MeasurableSpace Ω]
    (l : List α) (f : α → Ω → ℂ) (ν : Measure Ω)
    (hf : ∀ i ∈ l, Integrable (f i) ν) :
    (∫ x, (l.map fun i => f i x).sum ∂ν) =
      (l.map fun i => ∫ x, f i x ∂ν).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, integral_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf a List.mem_cons_self)
      (closed_integrable_list_map_sum l f ν (fun i hi => hf i (List.mem_cons_of_mem a hi)))]
    rw [ih (fun i hi => hf i (List.mem_cons_of_mem a hi))]

private theorem closed_integrable_combination (n : ℕ) (ν : Measure ℝ)
    (F : (Fin n → Fin 4) → Equiv.Perm (Fin n) → (Fin n → Fin 4) →
      List (Fin n × Fin n) → ℝ → ℂ)
    (hF : ∀ a σ μ P, Integrable (F a σ μ P) ν) :
    Integrable (fun L => ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n),
      ∑ μ : Fin n → Fin 4, ((maxwellClosedPairings n).map fun P => F a σ μ P L).sum) ν := by
  exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ (fun σ _ =>
    integrable_finset_sum _ (fun μ _ => closed_integrable_list_map_sum _ _ ν
      (fun P _ => hF a σ μ P))))

private theorem closed_integral_combination (n : ℕ) (ν : Measure ℝ)
    (F : (Fin n → Fin 4) → Equiv.Perm (Fin n) → (Fin n → Fin 4) →
      List (Fin n × Fin n) → ℝ → ℂ)
    (hF : ∀ a σ μ P, Integrable (F a σ μ P) ν) :
    (∫ L, ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n),
      ∑ μ : Fin n → Fin 4, ((maxwellClosedPairings n).map fun P => F a σ μ P L).sum ∂ν) =
      ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
        ((maxwellClosedPairings n).map fun P => ∫ L, F a σ μ P L ∂ν).sum := by
  classical
  have hμ a σ μ := closed_integrable_list_map_sum (maxwellClosedPairings n)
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
  exact closed_integral_list_map_sum _ _ ν (fun P _ => hF a σ μ P)

/-- The whole fixed-order closed coefficient, with the factorial and
every finite graph choice, is integrable under the same common law. -/
theorem maxwell_closed_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (fun L => maxwellClosedGraphCoefficient m L n) (Ioi 0) ν := by
  have h := (closed_integrable_combination n (ν.restrict (Ioi 0))
    (fun a σ μ P L => ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P)
    (fun a σ μ P => maxwell_closed_graph_depth_integrable hm a μ σ P ν moment)).const_mul
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_closed_graph_coefficient_expansion hm hL n).symm

/-- At every finite order, the entire finite closed coefficient may be
averaged over depth first and then have its Fourier cutoff removed. -/
theorem maxwell_closed_coefficient_cutoff_depth_tendsto {m : ℝ} (hm : 0 < m)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n ∂ν)
      atTop (𝓝 (∫ L in Ioi (0 : ℝ), maxwellClosedGraphCoefficient m L n ∂ν)) := by
  classical
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ),
        (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n ∂ν) =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellClosedPairings n).map fun P => ∫ L in Ioi (0 : ℝ),
            ∑ q ∈ maxwellMatterTupleCutoff n s,
              maxwellClosedPairingAmplitude m L q a μ σ P ∂ν).sum := by
    simp_rw [maxwell_full_spin_finite_graph_coefficient_expanded]
    rw [integral_const_mul]
    congr 1
    exact closed_integral_combination n (ν.restrict (Ioi 0)) _
      (fun a σ μ P => maxwell_closed_graph_cutoff_depth_integrable hm a μ σ P ν moment s)
  have hfull : (∫ L in Ioi (0 : ℝ), maxwellClosedGraphCoefficient m L n ∂ν) =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((maxwellClosedPairings n).map fun P => ∫ L in Ioi (0 : ℝ),
            ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P ∂ν).sum := by
    have he : (fun L => maxwellClosedGraphCoefficient m L n) =ᵐ[ν.restrict (Ioi 0)]
        fun L => (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
          ∑ a : Fin n → Fin 4, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
            ((maxwellClosedPairings n).map fun P =>
              ∑' q, maxwellClosedPairingAmplitude m L q a μ σ P).sum := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      exact maxwell_closed_graph_coefficient_expansion hm hL n
    rw [integral_congr_ae he, integral_const_mul]
    congr 1
    exact closed_integral_combination n (ν.restrict (Ioi 0)) _
      (fun a σ μ P => maxwell_closed_graph_depth_integrable hm a μ σ P ν moment)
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
  exact maxwell_closed_graph_cutoff_depth_tendsto hm a μ σ P ν moment

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Closed Maxwell depth audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_dirac_vertex_continuous_depth,
    `UV.ExpandedFredholm.maxwell_closed_pairing_continuous_depth,
    `UV.ExpandedFredholm.maxwell_closed_graph_depth_bound_eq_norm_sum,
    `UV.ExpandedFredholm.maxwell_closed_graph_depth_bound_integrable,
    `UV.ExpandedFredholm.maxwell_closed_graph_cutoff_depth_integrable,
    `UV.ExpandedFredholm.maxwell_closed_graph_depth_integrable,
    `UV.ExpandedFredholm.maxwell_closed_graph_cutoff_depth_tendsto,
    `UV.ExpandedFredholm.maxwell_closed_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_closed_coefficient_cutoff_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing closed Maxwell depth root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved closed Maxwell depth axiom {dependency}"
  Lean.logInfo m!"Closed Maxwell depth roots passed: {roots.size}"
  Lean.logInfo m!"Closed Maxwell depth namespace audit passed: {names.length}"
  Lean.logInfo m!"Closed Maxwell depth transitive axioms: {state.axioms.toList}"
