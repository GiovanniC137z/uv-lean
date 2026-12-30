import UV.AxialBridgeGround

/-! The actual integrated inverse eighth moment diverges at every positive duration, already on the ground component. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


theorem infinite_contact (ht : 0<t) :
    (∫⁻ r,insertion r ∂marginal t)=⊤ := by
  obtain ⟨hp,h⟩ := actual_neutral_tip
  have hv := h.eventually (lt_mem_nhds (half_lt_self hp))
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), neutralTipValue/2 < neutralProfile r ∧ r<1 :=
    hv.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨v,hv,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  have hs : Ioo 0 v ⊆ J := fun r hr => ⟨hr.1,(hq hr).2⟩
  let A := (lossFactor t*(neutralTipValue/2))^2
  have ha : 0<A := by unfold A lossFactor;positivity
  have hlt : (∫⁻ r in Ioo (0:ℝ) v,ENNReal.ofReal A*ENNReal.ofReal ((r^4)⁻¹))=⊤ := by
    rw [lintegral_const_mul _ (by fun_prop),divergent_power hv,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
  rw [marginal,lintegral_withDensity_eq_lintegral_mul₀' (diag_ae t) insertion_m.aemeasurable]
  apply top_unique
  rw [←hlt]
  have hm : volume.restrict (Ioo (0:ℝ) v) ≤ μ := by
    rw [radial_measure_eq_open];exact Measure.restrict_mono hs le_rfl
  refine (lintegral_mono_ae ?_).trans (lintegral_mono' hm le_rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_mono hm (ground_floor ht)] with r hr he
  have hr' := hr.1
  have hx : neutralTipValue/2 < neutralProfile r := (hq hr).1
  have hl : 0<lossFactor t := exp_pos _
  rw [Pi.mul_apply,insertion]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [←ENNReal.ofReal_mul ha.le,←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (lossFactor t*(r^2*(neutralTipValue/2)))^2*(r^8)⁻¹ := by unfold A;field_simp
    _ ≤ _ := by gcongr

end UV.AxialBridge
