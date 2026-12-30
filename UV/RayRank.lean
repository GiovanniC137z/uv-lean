import UV.RayFinite

/-! Equivalence with the rank-(L−1) subfamilies used in the geometric test, including the empty subfamily at one loop. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


variable {A : ι → EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ} {x y : EuclideanSpace ℝ (Fin L)}


def cut (A : ι → E →ₗ[ℝ] ℝ) (s : Finset ι) : E →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi (fun i : s => A i.val)

omit [Fintype ι] in
theorem cut_mem {s : Finset ι} : x∈LinearMap.ker (cut A s) ↔ ∀ i∈s,A i x=0 := by
  rw [LinearMap.mem_ker]
  constructor
  · exact fun h i hi => congrFun h (⟨i,hi⟩:s)
  · exact fun h => funext (fun i => h i i.property)

omit [Fintype ι] in
theorem rank_line (s : Finset ι) (hx : x≠0) (hs : x∈LinearMap.ker (cut A s)) :
    Module.finrank ℝ (LinearMap.range (cut A s)) + 1 = L ↔
    LinearMap.ker (cut A s) = Submodule.span ℝ {x} := by
  have hr := LinearMap.finrank_range_add_finrank_ker (cut A s)
  rw [finrank_euclideanSpace_fin] at hr
  have hn := finrank_span_singleton («K»:=ℝ) hx
  refine ⟨fun h => (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs)) (by omega)).symm,?_⟩
  intro he
  rwa [he,hn] at hr

theorem rank_iff (hx : ‖x‖=1) :
    x∈directions A ↔ ∃ s : Finset ι,(∀ i∈s,A i x=0) ∧
      Module.finrank ℝ (LinearMap.range (cut A s)) + 1 = L := by
  classical
  have hn : x≠0 := norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero)
  constructor
  · intro hl
    let s := Finset.univ.filter (fun i => A i x=0)
    have hz : ∀ i∈s,A i x=0 := fun i h => (Finset.mem_filter.mp h).2
    refine ⟨s,hz,(rank_line s hn (cut_mem.mpr hz)).mpr ?_⟩
    refine le_antisymm (fun y hy => Submodule.mem_span_singleton.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (cut_mem.mpr hz)))
    obtain ⟨a,ha⟩ := hl.2 y (fun i hi => cut_mem.mp hy i (by simp [s,hi]))
    exact ⟨a,ha.symm⟩
  · rintro ⟨s,hs,hr⟩
    refine ⟨hx,fun y hy => ?_⟩
    have hm : y∈LinearMap.ker (cut A s) := cut_mem.mpr fun i hi => hy i (hs i hi)
    rw [(rank_line s hn (cut_mem.mpr hs)).mp hr] at hm
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a,ha.symm⟩

end UV.RayMargin
