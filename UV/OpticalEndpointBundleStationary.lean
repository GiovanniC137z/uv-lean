import UV.OpticalEndpointBundleTip
import UV.OpticalEndpointNormalization

/-! The fourth inverse power is integrable against the prepared density. Fubini transfers it to the whole slab without conditioning on an angular barrier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Gap UV.NeutralTipCharge UV.OpticalCurrentCone

open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

theorem fourth_law : Integrable (fun r:ℝ=>r⁻¹^4) UV.OpticalMoment.law := by
  unfold UV.OpticalMoment.law
  rw [UV.OpticalPairVolume.prepared_weight_measure,integrable_withDensity_iff_integrable_smul'
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  obtain ⟨m,b,⟨C,a⟩,_⟩:=neutral_profile_normalized
  have i:Integrable (fun r=>neutralProfile r^2) radialMeasure := by
    apply (integrable_const (C^2)).mono' (m.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [radial_in] with r h
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (b _ h).le (a _ h) 2
  apply i.congr
  filter_upwards [radial_in] with r h
  change _=(ENNReal.ofReal (r^4*neutralProfile r^2)).toReal • (r⁻¹^4)
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  have w:=h.1
  field_simp

theorem fourth_spend_finite : Integrable M.fourthSpend M.law := by
  let f:=fun r:ℝ=>r⁻¹^4
  let g:=fun x:ℝ × M.Path=>f (x.2.val x.1)
  have a (t:ℝ) : MeasurePreserving (fun p:M.Path=>p.val t) M.law UV.OpticalMoment.law :=
    ⟨observe t,neutral_continuous_radial_marginal M.ht t⟩
  have c:Continuous (fun x:ℝ × M.Path=>x.2.val x.1):=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  have m:Measurable g:=c.measurable.inv.pow_const (4:ℕ)
  have e:Measurable f:=measurable_id.inv.pow_const (4:ℕ)
  have i:Integrable g (M.slab.prod M.law) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t=>(a t).integrable_comp_of_integrable fourth_law,?_⟩
    apply (integrable_const (∫ r,‖f r‖ ∂UV.OpticalMoment.law)).congr
    filter_upwards with t
    exact (congrArg (fun μ=>∫ r,‖f r‖ ∂μ) (a t).map_eq.symm).trans
      (integral_map (a t).measurable.aemeasurable e.norm.aestronglyMeasurable)
  apply i.integral_prod_right.congr
  filter_upwards with p
  rw [fourthSpend,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]

end Model

end UV.OpticalMoment
