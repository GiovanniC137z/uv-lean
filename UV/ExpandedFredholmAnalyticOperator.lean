import UV.ExpandedFredholmAnalyticDeterminant
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The actual bounded operator represented by a summable nuclear family,
and a quantitative estimate of its finite-section determinant near one.
-/

noncomputable section
open Filter Matrix
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

variable {I H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def nuclearRankOne (v u : H) : H →L[ℂ] H := (innerSL ℂ v).smulRight u

theorem nuclear_rank_one_apply (v u x : H) :
    nuclearRankOne v u x = inner ℂ v x • u := rfl

theorem nuclear_rank_one_norm (v u : H) : ‖nuclearRankOne v u‖ = ‖v‖ * ‖u‖ := by
  rw [nuclearRankOne, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

def nuclearOperator (v u : I → H) : H →L[ℂ] H := ∑' i, nuclearRankOne (v i) (u i)

def nuclearCut (v u : I → H) (s : Finset I) : H →L[ℂ] H :=
  ∑ i ∈ s, nuclearRankOne (v i) (u i)

theorem nuclear_cut_apply (v u : I → H) (s : Finset I) (x : H) :
    nuclearCut v u s x = ∑ i ∈ s, inner ℂ (v i) x • u i := by
  simp only [nuclearCut, ContinuousLinearMap.sum_apply, nuclear_rank_one_apply]

section Complete

variable [CompleteSpace H]

theorem nuclear_operator_summable (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Summable (fun i => nuclearRankOne (v i) (u i)) := by
  apply Summable.of_norm
  simpa only [nuclear_rank_one_norm] using hs

theorem nuclear_cut_tendsto (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Tendsto (nuclearCut v u) atTop (𝓝 (nuclearOperator v u)) :=
  (nuclear_operator_summable v u hs).hasSum

theorem nuclear_tail_norm_tendsto (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Tendsto (fun s => ‖nuclearOperator v u - nuclearCut v u s‖) atTop (𝓝 0) := by
  have h : Tendsto (fun _ : Finset I => nuclearOperator v u) atTop
      (𝓝 (nuclearOperator v u)) := tendsto_const_nhds
  simpa only [sub_self, norm_zero] using
    (h.sub (nuclear_cut_tendsto v u hs)).norm

end Complete

theorem nuclear_map_weight_le (B : H →L[ℂ] H) (v u : I → H) (i : I) :
    ‖v i‖ * ‖B (u i)‖ ≤ ‖B‖ * (‖v i‖ * ‖u i‖) := by
  have h := mul_le_mul_of_nonneg_left (B.le_opNorm (u i)) (norm_nonneg (v i))
  convert h using 1
  ring

theorem nuclear_map_summable (B : H →L[ℂ] H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Summable (fun i => ‖v i‖ * ‖B (u i)‖) :=
  (hs.mul_left ‖B‖).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (nuclear_map_weight_le B v u)

theorem nuclear_map_tsum_le (B : H →L[ℂ] H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    (∑' i, ‖v i‖ * ‖B (u i)‖) ≤ ‖B‖ * (∑' i, ‖v i‖ * ‖u i‖) := by
  simpa only [tsum_mul_left] using
    Summable.tsum_le_tsum (nuclear_map_weight_le B v u)
      (nuclear_map_summable B v u hs) (hs.mul_left ‖B‖)

variable [DecidableEq I]

def nuclearSectionMatrix (v u : I → H) (s : Finset I) : Matrix s s ℂ :=
  1 - Matrix.of (fun i j : s => inner ℂ (v i) (u j))

theorem nuclear_section_matrix_eq (v u : I → H) (s : Finset I) :
    nuclearSectionMatrix v u s =
      1 + Matrix.of (fun i j : s => -inner ℂ (v i) ((1 : ℂ) • u j)) := by
  simp only [nuclearSectionMatrix, one_smul, sub_eq_add_neg]
  rfl

theorem nuclear_section_tendsto (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Tendsto (fun s => (nuclearSectionMatrix v u s).det) atTop
      (𝓝 (SectorPlane.schurNuclearDet v u)) := by
  have h := (nuclear_sections_uniform_on_compact v u hs
    (isCompact_singleton : IsCompact ({(1 : ℂ)} : Set ℂ))).tendsto_at
    (Set.mem_singleton (1 : ℂ))
  simpa only [← nuclear_section_matrix_eq, one_smul] using h

/-- This estimate vanishes with the nuclear norm-product majorant; it is
stronger than the absolute determinant bound needed for entireness. -/
theorem nuclear_section_sub_one_le (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (s : Finset I) :
    ‖(nuclearSectionMatrix v u s).det - 1‖ ≤
      Real.exp (∑' i, ‖v i‖ * ‖u i‖) - 1 := by
  let c : I → ℝ := fun i => ‖v i‖ * ‖u i‖
  have hc (i : I) : 0 ≤ c i := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : (∅ : Finset I) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset s)
  have hsum : (nuclearSectionMatrix v u s).det - 1 =
      ∑ t ∈ s.powerset.erase ∅, nuclearMinor v u t := by
    rw [nuclear_section_matrix_eq, nuclear_finite_section_eq]
    simp only [one_pow, one_mul]
    rw [← Finset.sum_erase_add _ _ he]
    simp only [nuclearMinor, Matrix.det_isEmpty, add_sub_cancel_right]
  have hprod : (∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, c i) + 1 =
      ∑ t ∈ s.powerset, ∏ i ∈ t, c i := by
    simpa only [Finset.prod_empty] using
      Finset.sum_erase_add s.powerset (fun t => ∏ i ∈ t, c i) he
  have hbound := sum_products_le_exp c hc hs s.powerset
  rw [hsum]
  calc
    _ ≤ ∑ t ∈ s.powerset.erase ∅, ‖nuclearMinor v u t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, c i :=
      Finset.sum_le_sum (fun t _ => nuclear_minor_norm_le v u t)
    _ ≤ Real.exp (∑' i, c i) - 1 := by linarith only [hprod, hbound]

theorem nuclear_section_map_bound (B : H →L[ℂ] H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (s : Finset I) :
    ‖(nuclearSectionMatrix v (fun i => B (u i)) s).det‖ ≤
      Real.exp (‖B‖ * (∑' i, ‖v i‖ * ‖u i‖)) := by
  have h := nuclear_finite_section_bound v (fun i => B (u i))
    (nuclear_map_summable B v u hs) (R := 1) zero_le_one
    (z := 1) (by simp) s
  rw [← nuclear_section_matrix_eq v (fun i => B (u i)) s] at h
  simp only [one_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (nuclear_map_tsum_le B v u hs))

theorem nuclear_section_map_sub_one_le (B : H →L[ℂ] H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (s : Finset I) :
    ‖(nuclearSectionMatrix v (fun i => B (u i)) s).det - 1‖ ≤
      Real.exp (‖B‖ * (∑' i, ‖v i‖ * ‖u i‖)) - 1 :=
  (nuclear_section_sub_one_le v (fun i => B (u i)) (nuclear_map_summable B v u hs) s).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr (nuclear_map_tsum_le B v u hs)) 1)

end UV.ExpandedFredholm
