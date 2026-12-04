import UV.CompletionRootMagneticSpatialGraph

/-! An actual graph-core criterion for maximal real L² multipliers.
Density of the shifted image is sufficient because the reciprocal of
`w+i` and its product with `w` have norm at most one. The proof controls
both graph coordinates, not only the ambient Hilbert-space norm.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace UV.RootMagneticGraphCoreCriterion

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ)

abbrev realMultiplier := UV.sourceL2Multiplier μ (fun x => (w x : ℂ))

def shiftOnCore (C : Submodule ℂ (Lp ℂ 2 μ))
    (hC : C ≤ (realMultiplier μ w).domain) : C →ₗ[ℂ] Lp ℂ 2 μ :=
  (realMultiplier μ w).toFun.comp (Submodule.inclusion hC) + Complex.I • C.subtype

theorem shiftOnCore_apply (C : Submodule ℂ (Lp ℂ 2 μ))
    (hC : C ≤ (realMultiplier μ w).domain) (f : C) :
    shiftOnCore μ w C hC f =
      realMultiplier μ w ⟨(f : Lp ℂ 2 μ), hC f.property⟩ +
        Complex.I • (f : Lp ℂ 2 μ) := rfl

theorem imaginary_shift_graph_bounds (f : (realMultiplier μ w).domain) :
    ‖(f : Lp ℂ 2 μ)‖ ≤
        ‖realMultiplier μ w f + Complex.I • (f : Lp ℂ 2 μ)‖ ∧
      ‖realMultiplier μ w f‖ ≤
        ‖realMultiplier μ w f + Complex.I • (f : Lp ℂ 2 μ)‖ := by
  let z := realMultiplier μ w f + Complex.I • (f : Lp ℂ 2 μ)
  have hz : ⇑z =ᵐ[μ] fun x => ((w x : ℂ) + Complex.I) * f.val x := by
    filter_upwards [Lp.coeFn_add (realMultiplier μ w f) (Complex.I • f.val),
      UV.sourceL2Multiplier_coe μ (fun x => (w x : ℂ)) f,
      Lp.coeFn_smul Complex.I f.val] with x ha ht hs
    change (realMultiplier μ w f + Complex.I • f.val) x = _
    rw [ha, Pi.add_apply, show (realMultiplier μ w f) x = _ from ht, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hz] with x hx
    rw [hx, norm_mul]
    have hb : 1 ≤ ‖(w x : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((w x : ℂ) + Complex.I)
    exact (one_mul ‖f.val x‖).symm.trans_le
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hz, UV.sourceL2Multiplier_coe μ (fun x => (w x : ℂ)) f]
      with x hx ht
    rw [hx, ht, norm_mul, norm_mul]
    have hb : ‖(w x : ℂ)‖ ≤ ‖(w x : ℂ) + Complex.I‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        Complex.abs_re_le_norm ((w x : ℂ) + Complex.I)
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- A dense shifted image gives the actual graph closure. No graph-core
or closure identity occurs among the hypotheses. -/
theorem realMultiplier_hasCore_of_dense_shift (hw : Measurable w)
    (C : Submodule ℂ (Lp ℂ 2 μ)) (hC : C ≤ (realMultiplier μ w).domain)
    (hDense : DenseRange (shiftOnCore μ w C hC)) :
    (realMultiplier μ w).HasCore C := by
  let T := realMultiplier μ w
  let R := T.domRestrict C
  have hclosed : T.IsClosed := (UV.sourceL2Multiplier_real_selfAdjoint μ w hw).isClosed
  have hclosable : R.IsClosable :=
    hclosed.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hgraph : R.graph.topologicalClosure = T.graph := by
    apply le_antisymm
    · exact Submodule.topologicalClosure_minimal R.graph
        (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hclosed
    · intro p hp
      obtain ⟨f, rfl⟩ := T.mem_graph_iff'.mp hp
      change ((f : Lp ℂ 2 μ), T f) ∈ closure (R.graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hDense
        (T f + Complex.I • (f : Lp ℂ 2 μ)) ε hε
      let g : T.domain := ⟨(a : Lp ℂ 2 μ), hC a.property⟩
      let gR : R.domain := ⟨(a : Lp ℂ 2 μ), ⟨a.property, hC a.property⟩⟩
      have hg : R gR = T g := LinearPMap.domRestrict_apply rfl
      have hshift : T (f - g) + Complex.I • ((f - g : T.domain) : Lp ℂ 2 μ) =
          (T f + Complex.I • (f : Lp ℂ 2 μ)) - shiftOnCore μ w C hC a := by
        rw [shiftOnCore_apply, LinearPMap.map_sub]
        change T f - T g + Complex.I • ((f : Lp ℂ 2 μ) - (g : Lp ℂ 2 μ)) = _
        rw [smul_sub]
        abel
      have hbound := imaginary_shift_graph_bounds μ w (f - g)
      rw [hshift] at hbound
      have hclose : ‖T (f - g) + Complex.I • ((f - g : T.domain) : Lp ℂ 2 μ)‖ < ε := by
        rw [hshift, ← dist_eq_norm]
        exact ha
      rw [hshift] at hclose
      refine ⟨((a : Lp ℂ 2 μ), R gR), R.mem_graph gR, ?_⟩
      rw [Prod.dist_eq, hg]
      apply max_lt_iff.mpr
      constructor
      · rw [dist_eq_norm]
        exact hbound.1.trans_lt hclose
      · rw [dist_eq_norm, ← LinearPMap.map_sub]
        exact hbound.2.trans_lt hclose
  refine ⟨hC, ?_⟩
  apply LinearPMap.eq_of_eq_graph
  exact hclosable.graph_closure_eq_closure_graph.symm.trans hgraph

end UV.RootMagneticGraphCoreCriterion

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the real-multiplier graph-core audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticGraphCoreCriterion.shiftOnCore_apply,
    `UV.RootMagneticGraphCoreCriterion.imaginary_shift_graph_bounds,
    `UV.RootMagneticGraphCoreCriterion.realMultiplier_hasCore_of_dense_shift
  ]
  for name in roots do
    unless env.contains name do throwError "Missing real-multiplier graph-core theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticGraphCoreCriterion).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticGraphCoreCriterion"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved real-multiplier graph-core axiom {name}"
  Lean.logInfo m!"Real-multiplier graph-core public roots: {roots.size}"
  Lean.logInfo m!"Real-multiplier graph-core compiled declarations: {names.length}"
  Lean.logInfo m!"Real-multiplier graph-core transitive axioms: {state.axioms.toList}"
