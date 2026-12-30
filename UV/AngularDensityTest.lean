import UV.AngularThreshold
import UV.DurationSlack
import UV.DurationNondecay

/-! Both comparisons allow a nonfactorizing measurable joint density
with a.e. bounds. A one-sided envelope suffices in the strict regime. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

open UV.AngularWord UV.ExpandedNormalWord

theorem all_meas (S : NormalWordSpectra) (p : Fin (n+1) → ℝ) (s : Fin (n+1) → ℤ) :
    Measurable (allCharged S p s) := by
  unfold allCharged
  apply Measurable.ennreal_tsum
  intro j
  by_cases h : ∀ i, j+s i≠0
  · simp only [contribution,if_pos h]
    apply Measurable.lintegral_prod_right
    exact radialHeatWordIntegrand_measurable S p (fun i => j+s i)
  simp only [contribution,if_neg h]
  exact measurable_const

variable {P d : ℝ} {β : Fin (n+1) → ℝ}
  {g : (Fin (n+1) → ℝ) → ℝ≥0∞}

theorem lower_test {c : ℝ} (hc : 0<c) (hβ : ∀ i,0<β i) (hd : 0<d)
    (h : ∀ᵐ u ∂volume.restrict (box n d),
      ENNReal.ofReal (c*F P (∑ i,u i))*power β u ≤ g u)
    (hf : (∫⁻ u in box n d,g u)<⊤) :
    critical P < ∑ i,β i := by
  apply model_necessary hβ hd
  apply ENNReal.lt_top_of_mul_ne_top_right _ (ENNReal.ofReal_pos.mpr hc).ne'
  apply ne_of_lt
  rw [←lintegral_const_mul _ (model_meas _ _)]
  apply lt_of_le_of_lt _ hf
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (box_meas n d),h] with u hu h0
  have ht := Finset.sum_pos (fun i _ => (mem_box.mp hu i).1) Finset.univ_nonempty
  rw [model,←mul_assoc,←ENNReal.ofReal_mul hc.le]
  exact le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (F_sandwich P ht).1 hc.le)) le_rfl) h0

theorem upper_test {C : ℝ} (hC : 0<C) (hβ : ∀ i,0<β i) (hd : 0<d) (hd' : ((n:ℝ)+1)*d≤1)
    (h : ∀ᵐ u ∂volume.restrict (box n d),g u ≤
      ENNReal.ofReal (C*F P (∑ i,u i))*power β u)
    (hb : critical P < ∑ i,β i) :
    (∫⁻ u in box n d,g u)<⊤ := by
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hb
  let D := C*(1+(b-critical P)⁻¹)
  have h0 := sub_pos.mpr hb₁
  have hm := model_sufficient hβ hd ((critical_pos P).trans hb₁).le hb₂
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=D)) hm)
  rw [←lintegral_const_mul _ (model_meas _ _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (box_meas n d),h] with u hu h1
  have ht := Finset.sum_pos (fun i _ => (mem_box.mp hu i).1) Finset.univ_nonempty
  have hD : 0<D := by unfold D; positivity
  rw [model,←mul_assoc,←ENNReal.ofReal_mul hD.le]
  refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  dsimp [D]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (F_slack ⟨ht,(duration_bound hu).trans hd'⟩ hb₁) hC.le

end UV.DurationCorner
