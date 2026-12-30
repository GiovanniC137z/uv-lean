import UV.AngularMultiplicity

/-! Direct cardinal version of the charge count. Ties and repeated
cumulative shifts can only decrease this bound. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

theorem minimum_count {n : ℕ} (s : Fin (n+1) → ℤ) (h : ℤ) :
    ∃ A : Finset ℤ, (∀ j, j∈A ↔ (∀ i,h≤|j+s i|) ∧ ∃ i,|j+s i|=h) ∧
      A.card ≤ 2*(n+1) := by
  classical
  let U := (Finset.univ : Finset (Fin (n+1)))
  let B := U.image (fun i => h - s i) ∪ U.image (fun i => -h - s i)
  let q (j : ℤ) := (∀ i,h≤|j+s i|) ∧ ∃ i,|j+s i|=h
  refine ⟨B.filter q,fun j => ?_,?_⟩
  · rw [Finset.mem_filter]
    refine ⟨fun hh => hh.2,fun hh => ⟨?_,hh⟩⟩
    obtain ⟨i,hi⟩ := hh.2
    by_cases hp : 0≤j+s i
    · rw [abs_of_nonneg hp] at hi
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by omega⟩)
    rw [abs_of_neg (lt_of_not_ge hp)] at hi
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by omega⟩)
  apply le_trans (Finset.card_filter_le _ _)
  apply le_trans (Finset.card_union_le _ _)
  apply le_trans (add_le_add Finset.card_image_le Finset.card_image_le)
  rw [two_mul]
  simp only [U,Finset.card_univ,Fintype.card_fin,le_refl]

end UV.AngularWord
