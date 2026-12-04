import UV.CompletionDiracMaxwellPhotonMarks
import UV.CompletionDiracMaxwellOpenIncidence
import UV.CompletionDiracMaxwellWeightedBounds
import Lean.Util.CollectAxioms

/-! Physical graph bounds with arbitrary fixed external photon slots.

The enlarged Wick list includes the external photon modes and the
entire closed/open charged incidence. Its covariance product is a
bounded multiplier of the literal same charged-vertex product. Thus the
actual weighted routing estimates and shared-depth tail apply with no
new free momentum direction or changed photon covariance.
-/

noncomputable section
open MeasureTheory Matrix Filter Set
open UV.ChargedDirichlet
open UV.MarkedRoot.OrderedAction
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

def maxwellWickPairingProduct {α : Type*} (p : α → MaxwellMomentum)
    (μ : α → Fin 4) (P : List (α × α)) : ℂ :=
  (P.map fun e => maxwellWickCovariance (p e.1) (p e.2) (μ e.1) (μ e.2)).prod

theorem maxwell_wick_pairing_product_bound {α : Type*} (p : α → MaxwellMomentum)
    (μ : α → Fin 4) (P : List (α × α)) :
    ‖maxwellWickPairingProduct p μ P‖ ≤ (2 : ℝ) ^ P.length := by
  unfold maxwellWickPairingProduct
  induction P with
  | nil => simp
  | cons e P ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (maxwell_wick_covariance_bound _ _ _ _) ih
      (norm_nonneg _) (by norm_num)

def maxwellMarkedGraphPairingAmplitude {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) : ℂ :=
  (K * maxwellGraphVertexProduct g m L r.matter a b μ) *
    maxwellWickPairingProduct (Sum.elim r.photon externalMomentum)
      (Sum.elim μ externalPolarization) P

theorem maxwell_marked_graph_factor {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) :
    maxwellMarkedGraphPairingAmplitude g m L K a b μ externalMomentum externalPolarization P r =
      maxwellGraphPairingAmplitude g m L K a b μ [] r *
        maxwellWickPairingProduct (Sum.elim r.photon externalMomentum)
          (Sum.elim μ externalPolarization) P := by
  simp only [maxwellMarkedGraphPairingAmplitude, maxwellGraphPairingAmplitude,
    List.map_nil, List.prod_nil, mul_one]

/-- A pointwise factorization of amplitudes, not a factorization of
Gaussian expectations. The covariance factor contains all cross pairs. -/
theorem maxwell_marked_graph_norm_bound {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) :
    ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ externalMomentum externalPolarization P r‖ ≤
      (2 : ℝ) ^ P.length * ‖maxwellGraphPairingAmplitude g m L K a b μ [] r‖ := by
  rw [maxwell_marked_graph_factor, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (maxwell_wick_pairing_product_bound _ _ P) (norm_nonneg _)

theorem maxwell_marked_graph_sum_bound {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ
        externalMomentum externalPolarization P r‖) ≤
      ENNReal.ofReal ((2 : ℝ) ^ P.length) *
        ∑' r : Routing g.inPort g.outPort ok,
          ENNReal.ofReal ‖maxwellGraphPairingAmplitude g m L K a b μ [] r‖ := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  refine (ENNReal.ofReal_le_ofReal
    (maxwell_marked_graph_norm_bound g m L K a b μ externalMomentum externalPolarization P r)).trans_eq ?_
  exact ENNReal.ofReal_mul (by positivity)

theorem maxwell_marked_graph_absolute_sum {I E : ℕ} {β : Type*} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ
        externalMomentum externalPolarization P r‖) < ⊤ :=
  (maxwell_marked_graph_sum_bound g m L K a b μ externalMomentum externalPolarization P ok).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (maxwell_graph_absolute_sum hm hL g K a b μ [] ok))

theorem maxwell_marked_graph_shared_depth {I E : ℕ} {β : Type*} {m : ℝ}
    (hm : 0 < m) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ
        externalMomentum externalPolarization P r‖ ∂ν) < ⊤ := by
  apply lt_of_le_of_lt (lintegral_mono fun L =>
    maxwell_marked_graph_sum_bound g m L K a b μ externalMomentum externalPolarization P ok)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (maxwell_graph_shared_depth hm g K a b μ [] ok ν moment)

def maxwellMarkedGraphMomentumTail {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L R : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) : ℝ≥0∞ :=
  ∑' r : Routing g.inPort g.outPort ok,
    if ∃ i, R ≤ latticeFrequency (r.matter i) then
      ENNReal.ofReal ‖maxwellMarkedGraphPairingAmplitude g m L K a b μ
        externalMomentum externalPolarization P r‖ else 0

theorem maxwell_marked_graph_tail_bound {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m L R : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    maxwellMarkedGraphMomentumTail g m L R K a b μ externalMomentum externalPolarization P ok ≤
      ENNReal.ofReal ((2 : ℝ) ^ P.length) * maxwellGraphMomentumTail g m L R K a b μ [] ok := by
  rw [maxwellMarkedGraphMomentumTail, maxwellGraphMomentumTail, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  split_ifs with hr
  · refine (ENNReal.ofReal_le_ofReal
      (maxwell_marked_graph_norm_bound g m L K a b μ externalMomentum externalPolarization P r)).trans_eq ?_
    exact ENNReal.ofReal_mul (by positivity)
  · simp only [mul_zero, le_refl]

theorem maxwell_marked_graph_tail_depth_bound {I E : ℕ} {β : Type*}
    (g : MaxwellGraphIncidence I E) (m R : ℝ) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) :
    (∫⁻ L in Ioi (0 : ℝ),
      maxwellMarkedGraphMomentumTail g m L R K a b μ externalMomentum externalPolarization P ok ∂ν) ≤
      ENNReal.ofReal ((2 : ℝ) ^ P.length) *
        ∫⁻ L in Ioi (0 : ℝ), maxwellGraphMomentumTail g m L R K a b μ [] ok ∂ν := by
  calc
    _ ≤ ∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal ((2 : ℝ) ^ P.length) *
        maxwellGraphMomentumTail g m L R K a b μ [] ok ∂ν :=
      lintegral_mono fun L => maxwell_marked_graph_tail_bound g m L R K a b μ
        externalMomentum externalPolarization P ok
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The complete absolute tail after the shared depth average vanishes.
It controls every further finite carrier restriction by monotonicity. -/
theorem maxwell_marked_graph_tail_depth_tendsto_zero {I E : ℕ} {β : Type*} {m s : ℝ}
    (hm : 0 < m) (hs : 0 < s) (g : MaxwellGraphIncidence I E) (K : ℂ)
    (a b μ : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4)
    (P : List ((Fin (I + E) ⊕ β) × (Fin (I + E) ⊕ β)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((L⁻¹) ^ ((3 + s) * (I : ℝ))) ∂ν) < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ L in Ioi (0 : ℝ),
      maxwellMarkedGraphMomentumTail g m L R K a b μ externalMomentum externalPolarization P ok ∂ν)
      atTop (𝓝 0) := by
  have hbase := maxwell_graph_momentum_tail_tendsto_zero hm hs g K a b μ [] ok ν moment
  have hmajor : Tendsto (fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ P.length) *
      ∫⁻ L in Ioi (0 : ℝ), maxwellGraphMomentumTail g m L R K a b μ [] ok ∂ν)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hbase
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ((2 : ℝ) ^ P.length) ≠ ⊤))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ => zero_le _) (fun R => maxwell_marked_graph_tail_depth_bound
      g m R K a b μ externalMomentum externalPolarization P ok ν)

/-- The whole physical closed/open charged incidence and the external
photon insertions are averaged at once. The resulting amplitude has
exactly the enlarged positional Wick list bounded above. -/
theorem maxwell_graph_incidence_photon_marked_wick {I E : ℕ} {β : Type*} [Fintype β]
    (g : MaxwellGraphIncidence I E) (m L : ℝ) (K : ℂ) (q : Fin I → MaxwellMomentum)
    (a b : Fin (I + E) → Fin 4) (externalMomentum : β → MaxwellMomentum)
    (externalPolarization : β → Fin 4) :
    Integrable (fun ω => maxwellGraphGaussianProduct g m L K q a b ω *
      maxwellPhotonWord externalMomentum externalPolarization ω) maxwellGaussianMeasure ∧
    (∫ ω, maxwellGraphGaussianProduct g m L K q a b ω *
      maxwellPhotonWord externalMomentum externalPolarization ω ∂maxwellGaussianMeasure) =
      ∑ μ : Fin (I + E) → Fin 4,
        ((UV.CurvatureWick.matchings
          (Finset.univ.toList : List (Fin (I + E) ⊕ β)).length
          (Finset.univ.toList : List (Fin (I + E) ⊕ β))).map fun P =>
            maxwellMarkedGraphPairingAmplitude g m L K a b μ externalMomentum externalPolarization P
              (maxwellGraphRoutingOfMatter g q)).sum := by
  classical
  let p := fun v => portValue q (g.outPort v) - portValue q (g.inPort v)
  let c := fun v => maxwellDiracVertexCoefficient m L
    (portValue q (g.outPort v), a v) (portValue q (g.inPort v), b v)
  have h := maxwell_marked_vertex_product_wick p c externalMomentum externalPolarization
  have he : (fun ω => maxwellGraphGaussianProduct g m L K q a b ω *
      maxwellPhotonWord externalMomentum externalPolarization ω) =
      fun ω => K * ((∏ v, maxwellFiniteVertex p c ω v) *
        maxwellPhotonWord externalMomentum externalPolarization ω) := by
    funext ω
    exact mul_assoc _ _ _
  rw [he]
  refine ⟨h.1.const_mul K, ?_⟩
  rw [integral_const_mul, h.2]
  simp only [maxwellMarkedVertexWick, Finset.mul_sum, pairingSum,
    maxwellMarkedGraphPairingAmplitude, maxwellWickPairingProduct, maxwellGraphVertexProduct,
    maxwellGraphRoutingOfMatter, p, c, List.sum_map_mul_left, mul_assoc]
  have same_univ (u v : Fintype (Fin (I + E) → Fin 4)) : @Finset.univ _ u = @Finset.univ _ v :=
    congrArg (@Finset.univ (Fin (I + E) → Fin 4)) (Subsingleton.elim u v)
  apply Finset.sum_congr (same_univ _ _)
  intro μ _
  rfl

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Marked Maxwell graph-bound audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_wick_pairing_product_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_factor,
    `UV.ExpandedFredholm.maxwell_marked_graph_norm_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_sum_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_absolute_sum,
    `UV.ExpandedFredholm.maxwell_marked_graph_shared_depth,
    `UV.ExpandedFredholm.maxwell_marked_graph_tail_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_tail_depth_bound,
    `UV.ExpandedFredholm.maxwell_marked_graph_tail_depth_tendsto_zero,
    `UV.ExpandedFredholm.maxwell_graph_incidence_photon_marked_wick]
  for name in roots do
    unless env.contains name do throwError "Missing marked Maxwell graph-bound root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved marked Maxwell graph-bound axiom {dependency}"
  Lean.logInfo m!"Marked Maxwell graph-bound roots passed: {roots.size}"
  Lean.logInfo m!"Marked Maxwell graph-bound namespace audit passed: {names.length}"
  Lean.logInfo m!"Marked Maxwell graph-bound transitive axioms: {state.axioms.toList}"
