import UV.ShapeConcentration

/-! Pass from concentration to arbitrary real inverse powers. Finite moments are required for the real Bochner convention, and verified for the charged preparation separately. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
  {b : NormalReciprocalBasis} {c : ι → NormalReciprocalBasis}

theorem Common.inverse (H : Common μ m α b c d l) {N : ℝ} (hN : 0<N)
    (hi : ∀ i, Integrable (fun r => freeWeight (c i) m α r * r^(-N)) μ) :
    Tendsto (fun i => (∫ r,freeWeight (c i) m α r * r^(-N) ∂μ)/freeMass μ (c i) m α)
      l atTop := by
  apply tendsto_atTop.mpr
  intro y
  have hn : Tendsto (fun r : ℝ => (r^N)⁻¹) (𝓝[>] 0) atTop := by
    apply tendsto_inv_nhdsGT_zero.comp (f := fun r : ℝ => r^N)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [zero_rpow hN.ne'] using (continuous_rpow_const hN.le).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r) using rpow_pos_of_pos hr _
  obtain ⟨η,hη,hz⟩ := ((hn.eventually_gt_atTop (2*y)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [←rpow_neg hz.1.le] at hη
  have Ht := H.tail_zero hz.1 0
  simp only [zero_mul,exp_zero,one_mul] at Ht
  filter_upwards [Ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i ht
  have hM := H.mass_pos i
  rw [upperTail,div_lt_iff₀ hM] at ht
  have hlow : freeMass μ (c i) m α / 2 ≤ ∫ r in (Ici η)ᶜ,freeWeight (c i) m α r ∂μ := by
    have h := integral_add_compl (measurableSet_Ici (a:=η)) (H.finite i)
    unfold freeMass at *
    linarith only [h,ht]
  have hn' : 0 ≤ᶠ[ae μ] fun r => freeWeight (c i) m α r * r^(-N) :=
    H.positive.mono fun r hr => mul_nonneg (exp_pos _).le (rpow_nonneg hr.le _)
  apply (le_div_iff₀ hM).mpr
  calc
    _ ≤ freeMass μ (c i) m α /2 * η^(-N) := by
      linarith only [mul_lt_mul_of_pos_left hη hM]
    _ ≤ (∫ r in (Ici η)ᶜ, freeWeight (c i) m α r ∂μ)*η^(-N) :=
      mul_le_mul_of_nonneg_right hlow (rpow_nonneg hz.1.le _)
    _ ≤ ∫ r in (Ici η)ᶜ, freeWeight (c i) m α r * r^(-N) ∂μ := by
      rw [←integral_mul_const]
      apply integral_mono_ae ((H.finite i).integrableOn.mul_const _) (hi i).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ici.compl,ae_restrict_of_ae H.positive] with r hr hr'
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr'
        (not_le.mp (show ¬η ≤ r from hr)).le (neg_nonpos.mpr hN.le)) (exp_pos _).le
    _ ≤ _ := setIntegral_le_integral (hi i) hn'

end UV.FixedShape
