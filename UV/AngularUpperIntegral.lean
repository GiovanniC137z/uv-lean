import UV.AngularPointCharge

/-! Sum inside the radial integral. The exponentially small tail
costs only a constant times the inverse square root of duration. -/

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

def profileIntegral (P t : ℝ) := ∫⁻ r, ENNReal.ofReal (profile P t r) ∂μ

theorem profile_meas (P t : ℝ) : Measurable (profile P t) := by
  unfold profile decay
  fun_prop

theorem charged_series (S : NormalWordSpectra) {P t : ℝ} (hp : 0≤P) (ht : 0<t) :
    (∑' k,marked S P t k) ≤
      ENNReal.ofReal (256/t)*profileIntegral P t + ENNReal.ofReal (tailCost P/√t) := by
  have hm : ∀ k, Measurable (fun r => markAt S P t r k) := fun k =>
    (weight_meas P).mul ((modeHeatKernel_measurable S ((k:ℤ)+1)).comp
      (f:=fun r : ℝ => (t,r,r)) (measurable_const.prodMk (measurable_id.prodMk measurable_id))).ennreal_ofReal
  change (∑' k,∫⁻ r,markAt S P t r k ∂μ) ≤ _
  rw [←lintegral_tsum (f:=fun k r => markAt S P t r k) (fun k => (hm k).aemeasurable)]
  have hf := (profile_meas P t).ennreal_ofReal
  calc
    _ ≤ ∫⁻ r, ENNReal.ofReal (256/t)*ENNReal.ofReal (profile P t r)
        + ENNReal.ofReal (tailCost P/√t) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_interval] with r hr
      refine (ENNReal.tsum_le_tsum (mark_le_major S ht hr hp)).trans ?_
      obtain ⟨hs,h⟩ := major_bound (P:=P) ht hr.1
      have ht0 := tip_pos hp
      have hr0 := hr.1
      have h0 : ∀ k,0≤major P t r k := fun k => by unfold major mass geom; positivity
      rw [←ENNReal.ofReal_tsum_of_nonneg h0 hs,←ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le
    _ = _ := by
      rw [lintegral_add_left (measurable_const.mul hf),lintegral_const_mul _ hf,lintegral_const]
      simp [radialMeasure,volume_Ioc,profileIntegral]

theorem upper_integral {n : ℕ} (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    (s : Fin (n+1) → ℤ) (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i) :
    allCharged S p s u ≤ upperFactor n *
      (ENNReal.ofReal (256/(∑ i,u i))*profileIntegral (∑ i,p i) (∑ i,u i) +
        ENNReal.ofReal (tailCost (∑ i,p i)/√(∑ i,u i))) :=
  (reduce S s hp hu).trans (mul_le_mul' le_rfl (charged_series S
    (Finset.sum_nonneg (fun i _ => hp i)) (Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty)))

end UV.AngularWord
