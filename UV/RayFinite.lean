import UV.RayScalar

/-! Fixing the zero rows leaves at most two unit directions on a ray line. The full candidate set is a finite union of these pairs. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


variable {A : ι → EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ} {x y : EuclideanSpace ℝ (Fin L)}


theorem equal_support {x y : E} (hx : x∈directions A) (hy : y∈directions A)
    (he : support A x=support A y) : y = x ∨ y = -x := by
  obtain ⟨s,hs⟩ := hx.2 y (fun i hi => by
    by_contra h
    have hh := (support_mem A y i).mpr h
    rw [←he,support_mem] at hh
    exact hh hi)
  have hnorm := hy.1
  rw [hs,norm_smul,hx.1,mul_one,Real.norm_eq_abs] at hnorm
  rw [hs]
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hnorm with h|h
  · simp [h]
  simp [h]

theorem directions_finite (A : ι → E →ₗ[ℝ] ℝ) : (directions A).Finite := by
  classical
  let family (s : Finset ι) := {y | y∈directions A ∧ support A y=s}
  have hf (s) : (family s).Finite := by
    rcases (family s).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he]
      exact finite_empty
    refine (Set.finite_singleton (-x)).insert x |>.subset ?_
    intro y hy
    exact equal_support hx.1 hy.1 (hx.2.trans hy.2.symm)
  exact (Set.finite_iUnion hf).subset fun y hy => mem_iUnion.mpr ⟨_,hy,rfl⟩

theorem directions_min (h : ι → ℝ) (hn : (directions A).Nonempty) :
    ∃ v∈directions A,∀ x∈directions A, g A h v ≤ g A h x :=
  by
    classical
    let f := directions_finite A
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image f.toFinset (g A h)
      (by simpa using hn)
    exact ⟨x,by simpa using hx,fun y hy => hmin y (by simpa using hy)⟩

end UV.RayMargin
