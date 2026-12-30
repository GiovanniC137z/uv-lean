import UV.VisitPivotLimit

/-! Finite-rank orthogonal projections and the literal ordinary pivot on
their ranges. The basis of the whole space is independent of the cuts. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

open UV.SectorPlane

/-- Any finite-dimensional subspace, including the zero subspace. -/
structure SectionSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  space : Submodule ℂ H
  finite : FiniteDimensional ℂ space

attribute [instance] SectionSpace.finite

namespace SectionSpace

variable (S : SectionSpace H)

abbrev Idx := Fin (Module.finrank ℂ S.space)
def e (i : S.Idx) : H := stdOrthonormalBasis ℂ S.space i
def P : Op H := S.space.starProjection

omit [CompleteSpace H] in
theorem expand (x : H) : S.P x = ∑ i, ⟪S.e i,x⟫ • S.e i := by
  rw [P,Submodule.starProjection_apply,
    (stdOrthonormalBasis ℂ S.space).orthogonalProjection_eq_sum]
  simp [e]

omit [CompleteSpace H] in
theorem project_mem (x : H) : S.P x ∈ S.space := S.space.orthogonalProjection x |>.property

omit [CompleteSpace H] in
theorem fix (y : H) (hy : y ∈ S.space) : S.P y = y :=
  Submodule.starProjection_eq_self_iff.mpr hy

omit [CompleteSpace H] in
theorem idem (x : H) : S.P (S.P x) = S.P x := S.fix _ (S.project_mem x)

omit [CompleteSpace H] in
theorem norm : ‖S.P‖ ≤ 1 := S.space.starProjection_norm_le

theorem adjoint : S.P.adjoint = S.P := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,P,Submodule.inner_starProjection_left_eq_right]

omit [CompleteSpace H] in
theorem read (i : S.Idx) (x : H) : ⟪S.e i,S.P x⟫ = ⟪S.e i,x⟫ := by
  rw [P,←Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.mpr (show S.e i ∈ S.space from Submodule.coe_mem _)]

def coordinates (U : Op H) : Matrix S.Idx S.Idx ℂ := fun i j => ⟪S.e i,U (S.e j)⟫

/-- Finite-dimensional ordinary determinant of a right-supported operator.
No assumption that the range reduces U is needed. -/
theorem pivot {I : Type*} (b : HilbertBasis I ℂ H)
    {T : Op H} (small : ‖T‖ < 1) (support : ∀ x, T (S.P x) = T x) :
    pivotDet b T = (1-S.coordinates T).det := by
  classical
  have hs : HasSum (fun i => (innerSL ℂ (S.e i)).smulRight (T (S.e i))) T := by
    convert hasSum_fintype (fun i => (innerSL ℂ (S.e i)).smulRight (T (S.e i))) using 1
    ext x
    conv => lhs; rw [←support x,expand]
    simp [map_sum]
  have hsum := (hasSum_fintype (fun i => ‖S.e i‖*‖T (S.e i)‖)).summable
  have nu : NuclearCost S.Idx T _ := ⟨_,_,hsum,le_rfl,hs⟩
  have eq := (nuclear_pivot_sections b nu small).2
  have alt : Tendsto (fun s : Finset I => (1-schurSection b s T).det) atTop
      (𝓝 (schurNuclearDet S.e (fun i => T (S.e i)))) := by
    simpa using rectangular_composed_sections b S.e _ (ContinuousLinearMap.id ℂ H) hsum hs
  rw [tendsto_nhds_unique eq alt,sub_eq_add_neg,schur_det_principal_minors,
    schurNuclearDet,tsum_fintype]
  rfl

/-- Extend a net of projections by its limiting identity. -/
def full (s : X → SectionSpace H) (x : Option X) : Op H :=
  x.elim 1 (fun i => (s i).P)

omit [CompleteSpace H] in
theorem full_norm (s : X → SectionSpace H) (x : Option X) : ‖full s x‖ ≤ 1 := by
  cases x with
  | none => exact ContinuousLinearMap.norm_id_le
  | some i => exact (s i).norm

theorem full_strong (s : X → SectionSpace H)
    (hs : ∀ y, Tendsto (fun i => (s i).P y) l (𝓝 y)) :
    StrongPair (l.map some) none (full s) := by
  have left (y : Option X → H) (hy : Tendsto y (l.map some) (𝓝 (y none))) :
      Tendsto (fun x => full s x (y x)) (l.map some) (𝓝 (full s none (y none))) := by
    rw [tendsto_map'_iff] at hy ⊢
    have d : Tendsto (fun i => (s i).P (y (some i) - y none)) l (𝓝 0) := by
      apply squeeze_zero_norm (fun i => (s i).space.norm_starProjection_apply_le _)
      simpa using (hy.sub_const (y none)).norm
    change Tendsto (fun i => (s i).P (y (some i))) l (𝓝 (y none))
    simpa only [map_sub,sub_add_cancel,zero_add] using d.add (hs (y none))
  have eq (x) : (full s x).adjoint = full s x := by
    cases x with
    | none => exact ContinuousLinearMap.adjoint_id
    | some i => exact (s i).adjoint
  exact ⟨left,fun y hy => by simp only [eq]; exact left y hy⟩

end SectionSpace
end UV.VisitCycle
