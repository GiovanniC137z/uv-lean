import UV.OpticalEndpointHopBridge

/-! Disintegrate the exact weighted path law at the observed terminal radius. A new independent sample of the radius is never introduced. -/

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
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}
namespace Profile
variable (f:Profile a)

theorem end_sets {s:Set ℝ} (hs:MeasurableSet s) :
    (∫⁻ p in (fun p:RadialHistory T=>p.val T) ⁻¹' s, ENNReal.ofReal (f.endWeight p)
      ∂neutralContinuousRadialLaw ht)=∫⁻ r in s,ENNReal.ofReal (f.f r) ∂law := by
  let H:=s.indicator (fun _:ℝ=>(1:ℝ))
  have m: Measurable H := measurable_const.indicator hs
  have b (r:ℝ) : H r∈Icc (0:ℝ) 1 := by by_cases h:r∈s <;> simp [H,h]
  rw [←lintegral_indicator (hs.preimage (observe _)),←lintegral_indicator hs]
  refine Eq.trans ?_ ((f.end_test ht m b).trans ?_)
  · apply lintegral_congr
    intro p
    by_cases h:p.val T∈s <;> simp [H,h]
  apply lintegral_congr
  intro r
  by_cases h:r∈s <;> simp [H,h]

theorem distribute {F:ℝ × RadialHistory T→ℝ≥0∞} (m:Measurable F) :
    (∫⁻ r,∫⁻ p,F (r,p) ∂branch ht r ∂law)=
      ∫⁻ p,F (p.val T,p) ∂neutralContinuousRadialLaw ht := by
  rw [←Measure.lintegral_compProd m,disintegration,
    lintegral_map m (show Measurable (fun p : RadialHistory T=>(p.val T,p)) from (observe T).prodMk measurable_id)]

theorem conditional_ground :
    (fun r=>∫⁻ p,ENNReal.ofReal (f.endWeight p) ∂branch ht r)=ᵐ[law]
      fun r=>ENNReal.ofReal (f.f r) := by
  have m:= (f.endWeight_m ht).ennreal_ofReal
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (m.lintegral_kernel)
    f.m.ennreal_ofReal (fun s hs _=>?_)
  rw [←f.end_sets ht hs,←lintegral_indicator hs,←lintegral_indicator (hs.preimage (observe _))]
  let F (q:ℝ × RadialHistory T) := s.indicator (fun _=>ENNReal.ofReal (f.endWeight q.2)) q.1
  have hm:Measurable F := (m.comp measurable_snd).indicator (hs.preimage measurable_fst)
  refine Eq.trans ?_ ((distribute ht hm).trans ?_)
  · apply lintegral_congr
    intro r
    by_cases h:r∈s <;> simp [F,h]
  apply lintegral_congr
  intro p
  by_cases h:p.val T∈s <;> simp [F,h]

end Profile

end Hopping

end UV.OpticalMoment
