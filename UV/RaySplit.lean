import UV.RayScalar

/-! At a non-ray choose an independent displacement that preserves all zero rows. Two extreme ratios split the original direction without changing a sign. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


variable {A : ι → EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ} {x y : EuclideanSpace ℝ (Fin L)}


theorem split_exists (hA : faithful A) (hx : x≠0) (hl : ¬line A x) :
    ∃ (a b : ℝ) (y : E), a<b ∧
      (support A (b • x-y)).card < (support A x).card ∧
      (support A (y-a • x)).card < (support A x).card ∧
      ∀ i, |A i (b • x-y)| + |A i (y-a • x)|=(b-a)*|A i x| := by
  unfold line at hl
  push Not at hl
  obtain ⟨y,hy,hn⟩ := hl
  let r := fun i => A i y/A i x
  have hne : (support A x).Nonempty := by
    by_contra h
    exact hx (hA _ (fun i => by
      by_contra hi
      exact h ⟨i,(support_mem _ _ _).mpr hi⟩))
  obtain ⟨i,hi,hlo⟩ := Finset.exists_min_image _ r hne
  obtain ⟨j,hj,hhi⟩ := Finset.exists_max_image _ r hne
  have hr (k : ι) : A k y = r k * A k x := by
    by_cases h : A k x=0
    · rw [hy _ h,h,mul_zero]
    exact (div_mul_cancel₀ _ h).symm
  have hlt : r i<r j := by
    apply lt_of_le_of_ne (hlo j hj)
    intro h
    apply hn (r i)
    apply sub_eq_zero.mp
    apply hA
    intro k
    rw [map_sub,map_smul,smul_eq_mul,hr k]
    by_cases hk : A k x=0
    · rw [hk,mul_zero,mul_zero,sub_zero]
    have hmem := (support_mem A x k).mpr hk
    rw [show r k=r i by linarith [hhi k hmem,hlo k hmem],sub_self]
  refine ⟨r i,r j,y,hlt,?_,?_,?_⟩
  · refine drops A _ _ (fun k h => by simp [h,hy k h]) j ((support_mem A x j).mp hj) ?_
    rw [map_sub,map_smul,smul_eq_mul,hr j,sub_self]
  · refine drops A _ _ (fun k h => by simp [h,hy k h]) i ((support_mem A x i).mp hi) ?_
    rw [map_sub,map_smul,smul_eq_mul,hr i,sub_self]
  intro k
  by_cases hk : A k x=0
  · simp [hy k hk,hk]
  have hmem := (support_mem A x k).mpr hk
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hr k,
    ←sub_mul,←sub_mul (r k),abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (hhi _ hmem)),abs_of_nonneg (sub_nonneg.mpr (hlo _ hmem))]
  ring

end UV.RayMargin
