import UV.OpticalEndpointHopStationary

/-! Exchanging the two oppositely oriented half paths is exactly time reversal on the closed physical slab. The charged density factors into identical half weights. -/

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
variable (M : Model false)
open Hopping
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

attribute [local instance] RadialCut.lawProb

theorem paired_ground :
    (f.charged M.ht).map (pair M.ht)=
      (double M.half.ht).withDensity (fun q=>f.oneWeight q.1*f.oneWeight q.2) := by
  have d:M.law.map (pair M.ht)=double M.half.ht:=bisection M.ht
  have m:Measurable (fun q:Duo M.half.T=>f.oneWeight q.1*f.oneWeight q.2):=
    ((f.one_m M.half.ht).comp measurable_fst).mul ((f.one_m M.half.ht).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply (pair_m M.ht) hs,Hopping.Profile.charged,withDensity_apply _
    (hs.preimage (pair_m M.ht)),withDensity_apply _ hs,
    ←lintegral_indicator hs,←d]
  erw [lintegral_map (m.indicator hs) (pair_m M.ht),
    ←lintegral_indicator (hs.preimage (pair_m M.ht))]
  apply lintegral_congr
  intro p
  by_cases a:pair M.ht p∈s
  · rw [indicator_of_mem (show p∈pair M.ht ⁻¹' s from a),indicator_of_mem a,
      M.folded_density f p,ENNReal.ofReal_mul (f.endWeight_nn M.half.ht _)]
    rfl
  simp [a]

theorem ground_reversible :
    (f.charged M.ht).map (fun p=>(M.cut true p,M.cut false p))=
    (f.charged M.ht).map (fun p=>(M.cut false p,M.cut true p)) := by
  have e:(double M.half.ht).map Prod.swap=double M.half.ht := by
    rw [double,Measure.map_comp _ _ measurable_swap]
    apply Measure.bind_congr_right
    filter_upwards with r
    rw [Kernel.map_apply _ measurable_swap,Kernel.prod_apply,Measure.prod_swap]
  change (f.charged M.ht).map (Prod.swap ∘ pair M.ht)=(f.charged M.ht).map (pair M.ht)
  rw [←Measure.map_map measurable_swap (pair_m M.ht),M.paired_ground f]
  let w:=fun q:Duo M.half.T=>f.oneWeight q.1*f.oneWeight q.2
  have m:Measurable w:=
    ((f.one_m M.half.ht).comp measurable_fst).mul ((f.one_m M.half.ht).comp measurable_snd)
  ext s hs
  rw [Measure.map_apply measurable_swap hs,withDensity_apply _ (hs.preimage measurable_swap),
    withDensity_apply _ hs,←lintegral_indicator hs,←lintegral_indicator (hs.preimage measurable_swap)]
  conv_rhs=>rw [←e]
  erw [lintegral_map (m.indicator hs) measurable_swap]
  apply lintegral_congr
  intro q
  by_cases a:q.swap∈s <;> simp [a,w,mul_comm]

end Model

end UV.OpticalMoment
