import UV.OpticalEndpointBundleWindow

/-! The squared maximal interval bound trades a quadratic logarithmic loss against a geometric high-frequency remainder. This avoids any assumption of an external maximal Fourier theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open Gap Hopping.Window UV.MovingChargedDepth
variable {T:ℝ} (ht:0<T) (d:Data T)

def highC:=4+2*seriesC
theorem high_nn : 0≤highC:=add_nonneg (by norm_num) (mul_nonneg (by positivity) series_nn)

include ht
theorem covers_cost (n:ℕ) :
    (∫⁻ ν,covers d n ν)≤
      ENNReal.ofReal (50*(n:ℝ)^2*signal d+highC*T*d.B^2*(1/2:ℝ)^n) := by
  unfold covers
  rw [lintegral_add_left ((measurable_const.mul (pool_m d _).ennreal_ofReal).add
    (measurable_const.mul (box_m d _))),lintegral_add_left
      (measurable_const.mul (pool_m d _).ennreal_ofReal),
    lintegral_const_mul _ (pool_m d _).ennreal_ofReal,lintegral_const_mul _ (box_m d _),
    pool_cost ht,box_price ht,lintegral_tsum (fun m=>(band_m d (n+m)).aemeasurable)]
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum (fun m=>band_bound ht d (n+m)))).trans_eq ?_
  have c:=series_nn
  have u:=signal_nn d
  have r:=summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp_rw [pow_add (1/2:ℝ) n,←mul_assoc (seriesC*T*d.B^2) ((1/2:ℝ)^n)]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) (r.mul_left
    (seriesC*T*d.B^2*(1/2:ℝ)^n)),tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by norm_num: (0:ℝ)≤2),
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by norm_num;positivity)]
  congr 1
  unfold highC
  push_cast
  ring


end Magnetic

end UV.OpticalMoment
