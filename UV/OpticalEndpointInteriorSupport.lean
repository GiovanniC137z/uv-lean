import UV.OpticalEndpointInteriorPositive
import UV.OpticalEndpointGapObservations

/-! The true pair law sees every rectangle of positive endpoint masses, even for disjoint supports. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  UV.OpticalPairVolume.measurable_density_row UV.OpticalPairVolume.transitionDensity
  UV.OpticalPairVolume.transition_density_ae from UV.NeutralTipGroundKernel
open private UV.OpticalPairVolume.node UV.OpticalPairVolume.block_span from UV.ClosedFinishLag
open private UV.SeamAngular.node from UV.ContinueSeamClockLimit
local instance : IsProbabilityMeasure law := neutral_density_data.1

theorem ground_core : ∀ᵐ r ∂law,r∈core := by
  rw [law,UV.OpticalPairVolume.prepared_weight_measure]
  exact (withDensity_absolutelyContinuous ..).ae_le ae_core

theorem ground_row {t r : ℝ} (ht : 0<t) (hr : r∈core) :
    law ≪ neutralGroundKernel t r := by
  rw [law,UV.OpticalPairVolume.prepared_weight_measure,neutral_ground_kernel_interior t hr]
  refine (withDensity_absolutelyContinuous ..).trans
    (withDensity_absolutelyContinuous' ((UV.OpticalPairVolume.measurable_density_row t r).aemeasurable.congr
      (UV.OpticalPairVolume.transition_density_ae t hr)) ?_)
  filter_upwards [ae_core] with s hs
  exact (ENNReal.ofReal_pos.mpr (strict_transition ht hr hs)).ne'

theorem ratio_detect {v : RadialL2} (h : ∀ᵐ r ∂law,ratio v r=0) : v=0 := by
  have e : (fun r => (endpoint v).f r^2) =ᵐ[law] fun _ => (0:ℝ) := by
    filter_upwards [h] with r hr
    change ratio v r^2=0
    rw [hr];norm_num
  apply norm_eq_zero.mp
  rw [←endpoint_norm,size,integral_congr_ae e,integral_zero,sqrt_zero]

theorem pair_nonzero {t : ℝ} (ht : 0<t) {v w : RadialL2} (hv : v≠0) (hw : w≠0) :
    ¬ ∀ᵐ p ∂neutralContinuousRadialLaw ht, ratio v (p.val 0)*ratio w (p.val t)=0 := by
  intro h
  have a := UV.OpticalPairVolume.block_span ht (n:=0) (i:=0) (j:=1) (by decide) (by decide)
  simp only [UV.OpticalPairVolume.node,UV.SeamAngular.node,Nat.cast_one,Nat.cast_zero,pow_zero,
    mul_one,mul_zero,div_one,sub_self,sub_zero] at a
  have m : Measurable (fun p:RadialHistory t=>(p.val 0,p.val t)) := by fun_prop
  letI := neutral_ground_kernel_markov ht
  have k : ∀ᵐ q ∂law ⊗ₘ neutralGroundKernel t, ratio v q.1*ratio w q.2=0 := by
    change ∀ᵐ q ∂neutralGroundPairLaw t,_
    rw [←a,ae_map_iff (p:=fun q => ratio v q.1*ratio w q.2=0) m.aemeasurable (measurableSet_eq_fun
      (((endpoint v).m.comp measurable_fst).mul ((endpoint w).m.comp measurable_snd)) measurable_const)]
    exact h
  apply hv
  apply ratio_detect
  filter_upwards [ground_core,Measure.ae_ae_of_ae_compProd k] with r hr e
  by_contra hn
  apply hw
  apply ratio_detect
  filter_upwards [(ground_row ht hr).ae_le e] with s hs
  exact (mul_eq_zero.mp hs).resolve_left hn

end InteriorHeat

end UV.OpticalMoment
