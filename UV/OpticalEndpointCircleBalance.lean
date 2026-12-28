import UV.OpticalEndpointPrepared
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Reversibility of the normalized radial law for arbitrary nonnegative measurable tests on a link. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut

open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight UV.OpticalPairVolume.prepared_weight_balance
  UV.OpticalPairVolume.density_row UV.OpticalPairVolume.transitionDensity
  UV.OpticalPairVolume.transition_density_measurable UV.OpticalPairVolume.measurable_density_row
  from UV.NeutralTipGroundKernel

local instance lawProb : IsProbabilityMeasure law := neutral_density_data.1

theorem density {h : ℝ} (hh : 0<h) {f : ℝ→ℝ→ℝ≥0∞} (m : Measurable (Function.uncurry f)) :
    (∫⁻ r,∫⁻ s, f r s ∂neutralGroundKernel h r ∂law) =
    ∫⁻ r,∫⁻ s, (UV.OpticalPairVolume.preparedWeight r * UV.OpticalPairVolume.transitionDensity h r s) *
      f r s ∂radialMeasure ∂radialMeasure := by
  haveI := neutral_ground_kernel_markov hh
  have mi : Measurable (fun r=>∫⁻ s,f r s ∂neutralGroundKernel h r) := m.lintegral_kernel_prod_right'
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure,
    lintegral_withDensity_eq_lintegral_mul _ UV.OpticalPairVolume.prepared_weight_measurable
      mi]
  apply lintegral_congr_ae
  filter_upwards [radial_in] with r hr
  have ms : Measurable (f r) := m.comp (measurable_const.prodMk measurable_id)
  erw [Pi.mul_apply,UV.OpticalPairVolume.density_row h hr,
    lintegral_withDensity_eq_lintegral_mul _ (UV.OpticalPairVolume.measurable_density_row h r) ms,
    ←lintegral_const_mul _ ((UV.OpticalPairVolume.measurable_density_row h r).mul ms)]
  exact lintegral_congr fun s=> (mul_assoc ..).symm

theorem reversible {h : ℝ} (hh : 0<h) {f : ℝ→ℝ→ℝ≥0∞} (m : Measurable (Function.uncurry f)) :
    (∫⁻ r,∫⁻ s, f r s ∂neutralGroundKernel h r ∂law)=
    ∫⁻ s,∫⁻ r, f r s ∂neutralGroundKernel h s ∂law := by
  have m' : Measurable (Function.uncurry (fun s r=>f r s)) := m.comp measurable_swap
  rw [density hh m,density hh m',lintegral_lintegral_swap
    (((UV.OpticalPairVolume.prepared_weight_measurable.comp measurable_fst).mul
      (UV.OpticalPairVolume.transition_density_measurable h)).mul m).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [radial_in] with s hs
  apply lintegral_congr_ae
  filter_upwards [radial_in] with r hr
  rw [UV.OpticalPairVolume.prepared_weight_balance h hr hs]

end RadialCut

end UV.OpticalMoment
