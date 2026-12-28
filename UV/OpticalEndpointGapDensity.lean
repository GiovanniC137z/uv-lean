import UV.OpticalEndpointGapGround
import UV.OpticalEndpointVectors
import UV.ClosedFinishLag

/-! Uniform control by the actual stationary product for an arbitrary positive separation. The outer zero is essential for unrestricted radial endpoint data. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

open scoped NNReal
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  from UV.NeutralTipGroundKernel
open private UV.OpticalPairVolume.node UV.OpticalPairVolume.block_span from UV.ClosedFinishLag
open private UV.SeamAngular.node from UV.ContinueSeamClockLimit
local instance : IsProbabilityMeasure law := neutral_density_data.1

theorem scale_pos : 0<baseScale := by
  have e:=wave_pos (r:=1/2) (by constructor <;> norm_num)
  rw [wave_read (by constructor <;> norm_num)] at e
  exact lt_of_le_of_ne (sqrt_nonneg _) (fun z=>by rw [←z,div_zero] at e;exact lt_irrefl _ e)

theorem comparison {t : ℝ} (ht : 0<t) :
    ∃ C : ℝ,0<C ∧ ∀ r∈Ioo (0:ℝ) 1,∀ s∈Ioo (0:ℝ) 1,
      neutralGroundTransition t r s≤C*unitWave s^2 := by
  let K := ((t/2)/2)⁻¹^4
  have p:=overlap_positive
  have b:=scale_pos
  refine ⟨exp (t*energy)*K*overlap⁻¹^2*baseScale^2,by unfold K;positivity,?_⟩
  intro r hr s hs
  have u:=mode_pos hr
  have v:=mode_pos hs
  have e : (neutralFriedrichsKernel t r s).re≤K*(overlap⁻¹*mode r)*(overlap⁻¹*mode s) := by
    refine (Complex.re_le_norm _).trans ((wall_kernel ht le_rfl hr hs).trans ?_)
    have w:=wall_pos hr
    have z:=wall_pos hs
    unfold K
    gcongr
    · exact ground_control hr
    · exact ground_control hs
  change exp (t*energy)*(neutralFriedrichsKernel t r s).re*mode s/mode r≤_
  rw [wave_read hs]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (exp_nonneg _)) v.le) u.le).trans_eq ?_
  field_simp

theorem rows {t : ℝ} (ht : 0<t) :
    ∃ C : ℝ≥0,∀ r∈Ioo (0:ℝ) 1,neutralGroundKernel t r≤C • law := by
  obtain ⟨C,p,h⟩:=comparison ht
  let c : ℝ≥0 := ⟨C,p.le⟩
  refine ⟨c,fun r hr=>Measure.le_iff.mpr ?_⟩
  intro A hA
  rw [neutral_ground_kernel_interior _ hr,Measure.smul_apply,law,
    UV.OpticalPairVolume.prepared_weight_measure,withDensity_apply _ hA,withDensity_apply _ hA]
  change _≤(c:ℝ≥0∞) * (∫⁻ s in A,UV.OpticalPairVolume.preparedWeight s ∂radialMeasure)
  rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae radial_in] with s hs
  refine (ENNReal.ofReal_le_ofReal (h r hr s hs)).trans_eq ?_
  rw [ENNReal.ofReal_mul p.le,ENNReal.ofReal_eq_coe_nnreal p.le]
  congr 2
  unfold unitWave
  ring

theorem joint_ends {T : ℝ} (hT : 0<T) :
    ∃ C : ℝ≥0, (neutralContinuousRadialLaw hT).map (fun p=>(p.val 0,p.val T))
      ≤C • law.prod law := by
  obtain ⟨C,u⟩:=rows hT
  have a := UV.OpticalPairVolume.block_span hT (n:=0) (i:=0) (j:=1) (by decide) (by decide)
  simp only [UV.OpticalPairVolume.node,UV.SeamAngular.node,Nat.cast_one,Nat.cast_zero,pow_zero,
    mul_one,mul_zero,div_one,sub_self,sub_zero] at a
  refine ⟨C,?_⟩
  rw [a]
  have e : ∀ᵐ r ∂law,r∈Ioo (0:ℝ) 1 := by
    rw [law,UV.OpticalPairVolume.prepared_weight_measure]
    exact (withDensity_absolutelyContinuous ..).ae_le radial_in
  letI:=neutral_ground_kernel_markov hT
  refine Measure.le_iff.mpr fun A hA=>?_
  rw [neutralGroundPairLaw,Measure.compProd_apply hA,Measure.smul_apply,Measure.prod_apply hA]
  change _≤(C:ℝ≥0∞)*_
  rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [e] with r hr
  exact u r hr _

end Gap

end UV.OpticalMoment
