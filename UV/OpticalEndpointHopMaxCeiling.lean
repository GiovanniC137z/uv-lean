import UV.OpticalEndpointHopMaxSamples

/-! A measurable squared Fourier majorant simultaneously for all upper time limits, including the two endpoints. Its construction uses no martingale maximal inequality. -/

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

variable {T:ℝ} (ht:0<T) (d:Data T)
def box (n:ℕ) (ν:ℝ) := (Icc (-(radius T n)) (radius T n)).indicator
  (fun _=>ENNReal.ofReal ((d.B*mesh T n)^2)) ν

def band (n:ℕ) (ν:ℝ) :=
  ENNReal.ofReal largeC*box d n ν + ENNReal.ofReal smallC*batch d n ν

def ceiling (ν:ℝ) := box d 0 ν + ∑' n,band d n ν

theorem box_m (n:ℕ) : Measurable (box d n) := measurable_const.indicator measurableSet_Icc

theorem band_m (n:ℕ) : Measurable (band d n) :=
  (measurable_const.mul (box_m _ _)).add (measurable_const.mul (batch_m _ _))

theorem ceiling_m : Measurable (ceiling d) :=
  (box_m d 0).add (Measurable.ennreal_tsum (band_m d))

include ht in
theorem ceiling_le {t:ℝ} (a:t∈Icc 0 T) (ν:ℝ) :
    ENNReal.ofReal (‖intervalAmplitude 0 t d.f ν‖^2)≤ceiling d ν := by
  rcases shell ht ν with l|⟨n,h⟩
  · refine le_trans ?_ (le_add_right le_rfl : box d 0 ν≤ceiling d ν)
    have u:ν∈Icc (-(radius T 0)) (radius T 0) :=
      abs_le.mp (by simpa [radius,delta] using l)
    rw [box,indicator_of_mem u,mesh,pow_zero,div_one]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    have q:=uniform_length d.b ν 0 t
    rw [sub_zero,abs_of_nonneg a.1] at q
    exact q.trans (mul_le_mul_of_nonneg_left a.2 d.nn)
  obtain ⟨i,k,b⟩:=stencil ht d a h
  refine (ENNReal.ofReal_le_ofReal b).trans (le_trans ?_
    (le_add_left (ENNReal.le_tsum n) : band d n ν≤ceiling d ν))
  rw [band,box,indicator_of_mem (in_radius h ht),ENNReal.ofReal_add (mul_nonneg largeC_nn
      (sq_nonneg _)) (mul_nonneg smallC_nn (show 0≤fluctuation d n i ν from sq_nonneg _)),
    ENNReal.ofReal_mul largeC_nn,ENNReal.ofReal_mul smallC_nn]
  apply add_le_add le_rfl
  exact mul_le_mul' le_rfl (Finset.single_le_sum (f:=fun i=>ENNReal.ofReal
    (fluctuation d n i ν)) (fun _ _=>bot_le) k)

include ht in
theorem box_price (n:ℕ) :
    (∫⁻ ν,box d n ν) = ENNReal.ofReal (2*T*d.B^2*(1/2:ℝ)^n) := by
  unfold box
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,volume_Icc,
    ←ENNReal.ofReal_mul (sq_nonneg _),radius,delta,mesh]
  congr 1
  rw [show (1/2:ℝ)^n=(512:ℝ)^n/(32^n)^2 by
    rw [←pow_mul,mul_comm n 2,pow_mul,←div_pow];norm_num]
  field_simp
  ring

end Window

end Hopping

end UV.OpticalMoment
