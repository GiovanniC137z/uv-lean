import UV.CompletionRootMagneticVectorGenerator

/-! Finite components preserve a genuine graph-core closure, including
the bounded spin coupling between components. Consequently the full
generator of the actual vector heat semigroup is the closure of the
literal scalar differential graph with the actual Cartan spin matrix.
-/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
open UV.RootMagnetic UV.RootMagneticLandauTransform UV.RootMagneticSpatialGraph
open UV.RootMagneticDifferentialClosure UV.RootMagneticHeatGenerator
open UV.RootMagneticFiniteBlocks UV.RootMagneticSpinTrace UV.RootMagneticVectorGenerator

namespace UV.RootMagneticVectorClosure

section Finite

variable {K H : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def componentGraphMap (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H) (i : K) :
    (FiniteCarrier K H × FiniteCarrier K H) →L[ℂ] H × H :=
  ((PiLp.proj 2 (fun _ : K => H) i).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (((PiLp.proj 2 (fun _ : K => H) i).comp (ContinuousLinearMap.snd ℂ _ _)) -
      ((PiLp.proj 2 (fun _ : K => H) i).comp (S.comp (ContinuousLinearMap.fst ℂ _ _))))

omit [DecidableEq K] [CompleteSpace H] in
theorem componentGraphMap_apply (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H)
    (i : K) (p : FiniteCarrier K H × FiniteCarrier K H) :
    componentGraphMap S i p = (p.1 i, p.2 i - S p.1 i) := rfl

def componentGraph (L : Submodule ℂ (H × H))
    (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H) :
    Submodule ℂ (FiniteCarrier K H × FiniteCarrier K H) :=
  ⨅ i, L.comap (componentGraphMap S i).toLinearMap

omit [DecidableEq K] [CompleteSpace H] in
theorem componentGraph_mem (L : Submodule ℂ (H × H))
    (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H)
    (p : FiniteCarrier K H × FiniteCarrier K H) :
    p ∈ componentGraph L S ↔ ∀ i, (p.1 i, p.2 i - S p.1 i) ∈ L := by
  simp only [componentGraph, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, componentGraphMap_apply]

omit [DecidableEq K] [CompleteSpace H] in
theorem componentGraph_mono {L M : Submodule ℂ (H × H)}
    (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H) (h : L ≤ M) :
    componentGraph L S ≤ componentGraph M S := by
  intro p hp
  exact (componentGraph_mem M S p).mpr
    (fun i => h ((componentGraph_mem L S p).mp hp i))

omit [DecidableEq K] [CompleteSpace H] in
theorem componentGraph_closed (L : Submodule ℂ (H × H))
    (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H) (hL : IsClosed (L : Set (H × H))) :
    IsClosed (componentGraph L S : Set (FiniteCarrier K H × FiniteCarrier K H)) := by
  have he : (componentGraph L S : Set (FiniteCarrier K H × FiniteCarrier K H)) =
      ⋂ i, (componentGraphMap S i) ⁻¹' (L : Set (H × H)) := by
    ext p
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage, componentGraphMap_apply]
    exact componentGraph_mem L S p
  rw [he]
  exact isClosed_iInter (fun i => hL.preimage (componentGraphMap S i).continuous)

omit [DecidableEq K] [CompleteSpace H] in
/-- A finite family of actual scalar graph approximations gives a
simultaneous vector approximation. Continuity of the bounded coupling
preserves the image convergence; no new graph-core assumption is used. -/
theorem componentGraph_closure (L : Submodule ℂ (H × H))
    (S : FiniteCarrier K H →L[ℂ] FiniteCarrier K H) :
    (componentGraph L S).topologicalClosure = componentGraph L.topologicalClosure S := by
  apply le_antisymm
  · calc
      (componentGraph L S).topologicalClosure ≤
          (componentGraph L.topologicalClosure S).topologicalClosure :=
        Submodule.topologicalClosure_mono (componentGraph_mono S L.le_topologicalClosure)
      _ = _ := (componentGraph_closed L.topologicalClosure S L.isClosed_topologicalClosure).submodule_topologicalClosure_eq
  · intro p hp
    have hp' := (componentGraph_mem L.topologicalClosure S p).mp hp
    have hseq (i : K) : ∃ u : ℕ → H × H,
        (∀ n, u n ∈ L) ∧ Tendsto u atTop (𝓝 (p.1 i, p.2 i - S p.1 i)) :=
      mem_closure_iff_seq_limit.mp (hp' i)
    choose u hu hlim using hseq
    let f : ℕ → FiniteCarrier K H := fun n => WithLp.toLp 2 (fun i => (u i n).1)
    let q : ℕ → FiniteCarrier K H := fun n => WithLp.toLp 2 (fun i => (u i n).2)
    let z : ℕ → FiniteCarrier K H × FiniteCarrier K H := fun n => (f n, q n + S (f n))
    have hf : Tendsto f atTop (𝓝 p.1) := by
      apply finite_tendsto_iff.mpr
      intro i
      exact continuous_fst.continuousAt.tendsto.comp (hlim i)
    have hq : Tendsto q atTop (𝓝 (p.2 - S p.1)) := by
      apply finite_tendsto_iff.mpr
      intro i
      exact continuous_snd.continuousAt.tendsto.comp (hlim i)
    have hz : Tendsto z atTop (𝓝 p) := by
      have h := hf.prodMk_nhds (hq.add ((S.continuous.tendsto p.1).comp hf))
      simpa only [sub_add_cancel, Prod.mk.eta] using h
    have hm (n : ℕ) : z n ∈ componentGraph L S := by
      apply (componentGraph_mem L S _).mpr
      intro i
      change ((u i n).1, ((u i n).2 + S (f n) i) - S (f n) i) ∈ L
      simpa only [add_sub_cancel_right] using hu i n
    exact mem_closure_of_tendsto hz (Eventually.of_forall hm)

end Finite

def vectorLiteralGraph {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    Submodule ℂ (FiniteCarrier RootPolarization SpatialCarrier ×
      FiniteCarrier RootPolarization SpatialCarrier) :=
  componentGraph (literalDifferentialGraph hb v) (matrixAction (rootCartanSpin b))

theorem vectorLiteralGraph_closure {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    (vectorLiteralGraph hb v).topologicalClosure =
      componentGraph (spatialSpectralOperator hb v).graph (matrixAction (rootCartanSpin b)) := by
  rw [vectorLiteralGraph, componentGraph_closure, literal_magnetic_graph_closure]

/-- Full vector norm generator = closure of the literal magnetic
differential graph with all five polarizations and the Cartan spin
coupling. This includes the exact maximal domain in both directions. -/
theorem vector_heat_generator_literal_graph {b : ℝ} (hb : b ≠ 0) (v : ℝ) :
    {p : FiniteCarrier RootPolarization SpatialCarrier × FiniteCarrier RootPolarization SpatialCarrier |
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (vectorHeat hb v (positiveTime t) p.1 - p.1))
        (𝓝[>] 0) (𝓝 (-p.2))} = (vectorLiteralGraph hb v).topologicalClosure := by
  rw [vectorLiteralGraph_closure]
  ext p
  rw [mem_setOf_eq, SetLike.mem_coe, componentGraph_mem]
  exact vectorHeat_generator_iff hb v p.1 p.2

end UV.RootMagneticVectorClosure

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the literal vector graph-closure audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticVectorClosure.componentGraphMap_apply,
    `UV.RootMagneticVectorClosure.componentGraph_mem,
    `UV.RootMagneticVectorClosure.componentGraph_mono,
    `UV.RootMagneticVectorClosure.componentGraph_closed,
    `UV.RootMagneticVectorClosure.componentGraph_closure,
    `UV.RootMagneticVectorClosure.vectorLiteralGraph_closure,
    `UV.RootMagneticVectorClosure.vector_heat_generator_literal_graph
  ]
  for name in roots do
    unless env.contains name do throwError "Missing literal vector graph-closure theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticVectorClosure).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticVectorClosure"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved literal vector graph-closure axiom {name}"
  Lean.logInfo m!"Literal vector graph-closure public roots: {roots.size}"
  Lean.logInfo m!"Literal vector graph-closure compiled declarations: {names.length}"
  Lean.logInfo m!"Literal vector graph-closure transitive axioms: {state.axioms.toList}"
