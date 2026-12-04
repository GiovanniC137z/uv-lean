import UV.ExpandedFredholmAnalyticSeries
import UV.ExpandedFredholmAnalyticFoundations

/-! Entire complex-coupling dependence of the existing ordinary nuclear
Fredholm determinant. The coefficient bound is proved by the mixed Gram
inequality; the operator/action identification is a separate obligation.
-/

noncomputable section
open Matrix Filter Set
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

variable {I H : Type*} [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem nuclear_minor_norm_le (v u : I → H) (t : Finset I) :
    ‖nuclearMinor v u t‖ ≤ ∏ i ∈ t, (‖v i‖ * ‖u i‖) := by
  have h := SectorPlane.schur_mixed_gram_bound
    (fun i : t => v i) (fun j : t => -u j)
  simp only [inner_neg_right, norm_neg] at h
  exact h.trans_eq (Finset.prod_coe_sort t (fun i => ‖v i‖ * ‖u i‖))

theorem nuclear_det_eq_couplingSeries (v u : I → H) (z : ℂ) :
    SectorPlane.schurNuclearDet v (fun i => z • u i) =
      couplingSeries (nuclearMinor v u) z := by
  unfold SectorPlane.schurNuclearDet couplingSeries
  exact tsum_congr (fun t => nuclear_minor_smul v u z t)

/-- Entire dependence on complex coupling of the ordinary determinant,
assuming only summability of the actual rank-one norm products. -/
theorem nuclear_det_differentiable (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Differentiable ℂ (fun z : ℂ => SectorPlane.schurNuclearDet v (fun i => z • u i)) := by
  simpa only [nuclear_det_eq_couplingSeries] using
    coupling_differentiable (nuclearMinor v u) (fun i => ‖v i‖ * ‖u i‖)
      (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs
      (nuclear_minor_norm_le v u)

theorem nuclear_det_analyticAt (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => SectorPlane.schurNuclearDet v (fun i => w • u i)) z :=
  (nuclear_det_differentiable v u hs).analyticAt z

theorem nuclear_det_norm_le_exp (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖SectorPlane.schurNuclearDet v (fun i => z • u i)‖ ≤
      Real.exp (R * ∑' i, ‖v i‖ * ‖u i‖) := by
  simpa only [nuclear_det_eq_couplingSeries] using
    coupling_norm_le_exp (nuclearMinor v u) (fun i => ‖v i‖ * ‖u i‖)
      (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs
      (nuclear_minor_norm_le v u) hR hz

theorem nuclear_det_global_bound (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (z : ℂ) :
    ‖SectorPlane.schurNuclearDet v (fun i => z • u i)‖ ≤
      Real.exp (‖z‖ * ∑' i, ‖v i‖ * ‖u i‖) :=
  nuclear_det_norm_le_exp v u hs (norm_nonneg z) le_rfl

theorem nuclear_finite_section_eq (v u : I → H) (s : Finset I) (z : ℂ) :
    (1 + Matrix.of (fun i j : s => -inner ℂ (v i) (z • u j))).det =
      ∑ t ∈ s.powerset, z ^ t.card * nuclearMinor v u t := by
  rw [SectorPlane.schur_cut_minor_sum s (fun i j => -inner ℂ (v i) (z • u j))]
  exact Finset.sum_congr rfl (fun t _ => nuclear_minor_smul v u z t)

theorem nuclear_finite_section_bound (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (s : Finset I) :
    ‖(1 + Matrix.of (fun i j : s => -inner ℂ (v i) (z • u j))).det‖ ≤
      Real.exp (R * ∑' i, ‖v i‖ * ‖u i‖) := by
  rw [nuclear_finite_section_eq]
  exact coupling_partial_sum_bound (nuclearMinor v u) (fun i => ‖v i‖ * ‖u i‖)
    (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs
    (nuclear_minor_norm_le v u) hR hz s.powerset

/-- The finite-section determinants converge uniformly on every bounded
complex-coupling set, without a smallness condition on its radius. -/
theorem nuclear_sections_uniform_on_bounded (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R) (hK : ∀ z ∈ K, ‖z‖ ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset I => fun z : ℂ =>
        (1 + Matrix.of (fun i j : s => -inner ℂ (v i) (z • u j))).det)
      (fun z : ℂ => SectorPlane.schurNuclearDet v (fun i => z • u i)) atTop K := by
  simpa only [nuclear_finite_section_eq, nuclear_det_eq_couplingSeries] using
    coupling_sections_uniform_on_bounded (nuclearMinor v u) (fun i => ‖v i‖ * ‖u i‖)
      (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs
      (nuclear_minor_norm_le v u) hR hK

theorem nuclear_sections_uniform_on_compact (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun s : Finset I => fun z : ℂ =>
        (1 + Matrix.of (fun i j : s => -inner ℂ (v i) (z • u j))).det)
      (fun z : ℂ => SectorPlane.schurNuclearDet v (fun i => z • u i)) atTop K := by
  simpa only [nuclear_finite_section_eq, nuclear_det_eq_couplingSeries] using
    coupling_sections_uniform_on_compact (nuclearMinor v u) (fun i => ‖v i‖ * ‖u i‖)
      (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs
      (nuclear_minor_norm_le v u) hK

theorem nuclear_det_zero (v u : I → H) :
    SectorPlane.schurNuclearDet v (fun i => (0 : ℂ) • u i) = 1 := by
  rw [nuclear_det_eq_couplingSeries, coupling_zero]
  simp [nuclearMinor]

end UV.ExpandedFredholm
