import UV.OpticalEndpointHopDisintegrate

/-! Unit total mass with the charged energy restored. The radial measure is the square of the unitarized lowest wave, or r⁴ times the square of the original physical profile. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open RadialCut
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}
namespace Profile
variable (f:Profile a)

def marginalLaw := law.withDensity (fun r=>ENNReal.ofReal (f.f r)*ENNReal.ofReal (f.f r))

theorem marginal_eq :
    f.marginalLaw=radialMeasure.withDensity (fun r=>ENNReal.ofReal (a.u r^2)) := by
  unfold marginalLaw law
  rw [UV.OpticalPairVolume.prepared_weight_measure,←withDensity_mul _
    UV.OpticalPairVolume.prepared_weight_measurable (f.m.ennreal_ofReal.mul f.m.ennreal_ofReal)]
  apply withDensity_congr_ae
  filter_upwards [radial_in] with r h
  change ENNReal.ofReal (r^4*neutralProfile r^2)*
    (ENNReal.ofReal (f.f r)*ENNReal.ofReal (f.f r))=_
  rw [←ENNReal.ofReal_mul (f.cap _).1,←ENNReal.ofReal_mul (by positivity),←f.fits _ h]
  unfold unitWave
  congr 1
  ring

theorem profile_square :
    (∫ r,f.f r*f.f r ∂law)=1 := by
  rw [f.marginal,a.eigen.normalized.symm]
  apply integral_congr_ae
  filter_upwards [radial_in] with r h
  rw [mul_comm (f.f r),f.fits r h,sq]

instance marginal_prob : IsProbabilityMeasure f.marginalLaw := by
  constructor
  have k:Integrable (fun r=>f.f r*f.f r) law := by
    apply Integrable.of_bound (C:=f.C*f.C) (f.m.mul f.m).aestronglyMeasurable
    exact ae_of_all _ fun r=>by
      rw [Real.norm_of_nonneg (mul_nonneg (f.cap r).1 (f.cap r).1)]
      exact mul_self_le_mul_self (f.cap r).1 (f.cap r).2
  have e:=ofReal_integral_eq_lintegral_ofReal k
    (ae_of_all _ fun r=>mul_nonneg (f.cap r).1 (f.cap r).1)
  simp only [f.profile_square,ENNReal.ofReal_one,ENNReal.ofReal_mul (f.cap _).1] at e
  simpa [marginalLaw,withDensity_apply] using e.symm

theorem end_integral {F:ℝ→ℝ≥0∞} (m:Measurable F) :
    (∫⁻ p,ENNReal.ofReal (f.endWeight p)*F (p.val T) ∂neutralContinuousRadialLaw ht)=
      ∫⁻ r,ENNReal.ofReal (f.f r)*F r ∂law := by
  have h:Measurable (fun z:ℝ × RadialHistory T=>ENNReal.ofReal (f.endWeight z.2)*F z.1) :=
    ((f.endWeight_m ht).ennreal_ofReal.comp measurable_snd).mul (m.comp measurable_fst)
  rw [←distribute ht h]
  apply lintegral_congr_ae
  filter_upwards [f.conditional_ground ht] with r t
  rw [lintegral_mul_const _ (f.endWeight_m ht).ennreal_ofReal,t]

theorem terminal_law :
    (f.charged ht).map (fun p=>p.val T)=f.marginalLaw := by
  ext s hs
  rw [Measure.map_apply (observe _) hs,charged,withDensity_apply _ (hs.preimage (observe _)),
    marginalLaw,withDensity_apply _ hs,←lintegral_indicator (hs.preimage (observe _)),
    ←lintegral_indicator hs]
  let F:=s.indicator (fun r=>ENNReal.ofReal (f.f r))
  refine Eq.trans ?_ ((f.end_integral ht (F:=F) (f.m.ennreal_ofReal.indicator hs)).trans ?_)
  · apply lintegral_congr
    intro p
    by_cases t:p.val T∈s <;> simp [F,t,density,ENNReal.ofReal_mul (f.endWeight_nn ht p)]
  apply lintegral_congr
  intro r
  by_cases t:r∈s <;> simp [F,t]

instance charged_prob : IsProbabilityMeasure (f.charged ht) := by
  constructor
  have h := congrArg (fun μ:Measure ℝ=>μ Set.univ) (f.terminal_law ht)
  simpa [Measure.map_apply (observe _)] using h

end Profile

end Hopping

end UV.OpticalMoment
