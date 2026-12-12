import UV.CuspSelection
import UV.ThermalPairProjectedRealization

/-! A Borel test for completeness as well as orthonormality. It is enough
to check reconstruction on the countable occupation basis. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory TopologicalSpace Filter Set
open scoped ComplexInnerProductSpace Topology

private def canonical : HilbertBasis JointOccupation ℂ MatterOccupation :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem occupation_separable : SeparableSpace MatterOccupation := by
  have h := ((countable_range canonical).isSeparable.span (R := ℂ)).closure
  rw [← Submodule.topologicalClosure_coe,canonical.dense_span] at h
  exact isSeparable_univ_iff.mp h

private theorem basis_test (b : ℕ → MatterOccupation) :
    (∃ e : HilbertBasis ℕ ℂ MatterOccupation, ∀ i, b i = e i) ↔
    Orthonormal ℂ b ∧ ∀ z : JointOccupation,
      HasSum (fun i => ⟪b i,canonical z⟫ • b i) (canonical z) := by
  constructor
  · rintro ⟨e,h⟩
    rw [funext h]
    exact ⟨e.orthonormal,fun z => by
      simpa only [HilbertBasis.repr_apply_apply] using e.hasSum_repr (canonical z)⟩
  · rintro ⟨ho,hs⟩
    let M := Submodule.span ℂ (range b)
    have hspan : Submodule.span ℂ (range canonical) ≤ M.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      apply M.isClosed_topologicalClosure.mem_of_tendsto (hs z)
      exact Eventually.of_forall fun s => M.le_topologicalClosure
        (M.sum_mem fun i _ => M.smul_mem _ (Submodule.subset_span (mem_range_self i)))
    have h := (Submodule.span ℂ (range canonical)).topologicalClosure_minimal hspan
      M.isClosed_topologicalClosure
    rw [canonical.dense_span] at h
    exact ⟨HilbertBasis.mk ho h, fun i => congrFun (HilbertBasis.coe_mk ho h).symm i⟩

theorem full_basis_measurable [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation] :
    MeasurableSet {b : ℕ → MatterOccupation | ∃ e : HilbertBasis ℕ ℂ MatterOccupation, ∀ i, b i = e i} := by
  letI := occupation_separable
  simp only [basis_test,orthonormal_iff_ite]
  rw [measurableSet_setOf]
  refine Measurable.and (Measurable.forall fun i => Measurable.forall fun j => ?_)
    (Measurable.forall fun z => ?_)
  · exact measurableSet_setOf.mp (measurableSet_eq_fun
      ((show Continuous (fun b : ℕ → MatterOccupation => ⟪b i,b j⟫) by fun_prop).measurable)
      measurable_const)
  · let F := fun (s : Finset ℕ) (b : ℕ → MatterOccupation) => ∑ i ∈ s, ⟪b i,canonical z⟫ • b i
    have hc (s) : Continuous (F s) := by unfold F; fun_prop
    exact measurableSet_setOf.mp (measurableSet_tendsto_fun (l:=atTop) (f:=F)
      (fun s => (hc s).measurable) (measurable_const (a:=canonical z)))

end UV.ThermalPair.Smeared.Interaction.Cube
