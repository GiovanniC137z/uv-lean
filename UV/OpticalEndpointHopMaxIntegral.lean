import UV.OpticalEndpointHopMaxCeiling

/-! Maximal interval-primitive bound integrated in carrier frequency. Both the translation error and the sampled Fourier squares form summable geometric series. -/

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
namespace Window
open Gap

def seriesC := largeC*2+smallC*(2*π)
def maximalC := 2+seriesC*2

theorem series_nn : 0≤seriesC := add_nonneg (mul_nonneg largeC_nn (by norm_num))
  (mul_nonneg smallC_nn (by positivity))
theorem maximal_nn : 0≤maximalC := add_nonneg (by norm_num) (mul_nonneg series_nn (by norm_num))

variable {T:ℝ} (ht:0<T) (d:Data T)
include ht

theorem band_bound (n:ℕ) :
    (∫⁻ ν,band d n ν)≤ENNReal.ofReal (seriesC*T*d.B^2*(1/2:ℝ)^n) := by
  unfold band
  rw [lintegral_add_left (measurable_const.mul (box_m d n)),lintegral_const_mul _ (box_m d n),
    lintegral_const_mul _ (batch_m d n),box_price ht]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (batch_price ht d n))).trans_eq ?_
  rw [←ENNReal.ofReal_mul largeC_nn,←ENNReal.ofReal_mul smallC_nn,
    ←ENNReal.ofReal_add (mul_nonneg largeC_nn (by positivity))
      (mul_nonneg smallC_nn (by positivity))]
  congr 1
  unfold seriesC
  ring

theorem maximal :
    (∫⁻ ν,ceiling d ν)≤ENNReal.ofReal (maximalC*T*d.B^2) := by
  unfold ceiling
  rw [lintegral_add_left (box_m d 0),box_price ht,
    lintegral_tsum (fun n=>(band_m d n).aemeasurable)]
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum (band_bound ht d))).trans_eq ?_
  have c:=series_nn
  have b:=summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) (b.mul_left (seriesC*T*d.B^2)),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ←ENNReal.ofReal_add (by positivity) (by norm_num;positivity)]
  congr 1
  unfold maximalC
  ring

end Window

end Hopping

end UV.OpticalMoment
