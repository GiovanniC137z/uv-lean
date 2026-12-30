import UV.MarkLinkCriterion

/-! Sharp upper bound for the mean squared link mass and rigidity in the equality case. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


variable {s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem rigid (hs : 0<s) (hμ : ∀ᵐ b ∂μ,b∈Ioo 0 s)
    (hall : ∀ t : ℝ,1<t → |form μ (s*t)|^2 ≤ R t) :
    (∫ b,b ∂μ) ≤ s/2 ∧ ((∫ b,b ∂μ) = s/2 → ∀ᵐ b ∂μ,b=s/2) := by
  obtain ⟨hi,hm⟩ := (criterion hs hμ).mp hall
  have hb : Integrable (fun b => b) μ := by
    refine (integrable_const s).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hμ] with b h
    exact (norm_of_nonneg h.1.le).le.trans h.2.le
  let D := fun b => s*(1+b/(s-b))-4*b
  have hd : Integrable D μ :=
    (((integrable_const 1).add hi).const_mul s).sub (hb.const_mul 4)
  have he (b : ℝ) (h : b∈Ioo 0 s) :
      D b=(s-2*b)^2/(s-b) := by
    have hh := sub_pos.mpr h.2
    unfold D
    field_simp
    ring
  have hn : 0 ≤ᵐ[μ] D := by
    filter_upwards [hμ] with b h
    rw [he b h]
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr h.2).le
  have hl := integral_nonneg_of_ae hn
  have hu : (∫ b,D b ∂μ) ≤ 2*s-4*(∫ b,b ∂μ) := by
    unfold D
    rw [integral_sub ((show Integrable (fun b => 1+b/(s-b)) μ from (integrable_const 1).add hi).const_mul s) (hb.const_mul 4),
      integral_const_mul,integral_add (integrable_const _) hi,integral_const,integral_const_mul]
    simp [Measure.real]
    nlinarith
  refine ⟨by linarith,fun h => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hd).mp (by linarith)
  filter_upwards [hμ,hz] with b h h0
  change D b=0 at h0
  rw [he b h,div_eq_zero_iff] at h0
  rcases h0 with h0|h0
  · nlinarith
  · linarith [h.2]

end UV.MarkThreshold
