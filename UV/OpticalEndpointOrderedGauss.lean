import UV.OpticalEndpointOrderedState

/-! A temporal mode on an entire configuration is the Fourier transform of the sum of the oriented slab densities. The Gauss zero mode is removed before division. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable (p:M.Path) (k:Site)
def electricFactor (a:Address) :=
  if k=0 then (0:ℂ) else (M.placeWave k a.2.1-M.placeWave k a.2.2)/(‖M.momentum k‖:ℂ)

def chargeSlice (a:Address) (t:ℝ) :=
  (Ioc (0:ℝ) (M.clip a.1)).indicator
    (fun s=>M.electricFactor k a*(exp (-(M.aperture p s)*‖M.momentum k‖):ℂ)) t

theorem chargeSlice_m (a:Address) : Measurable (M.chargeSlice p k a) := by
  have h:Continuous (M.aperture p):=M.width_c.comp p.val.continuous
  exact (measurable_const.mul (Complex.measurable_ofReal.comp
    ((h.measurable.neg.mul_const _).exp))).indicator measurableSet_Ioc

theorem chargeSlice_le (a:Address) (t:ℝ) :
    ‖M.chargeSlice p k a t‖≤‖M.electricFactor k a‖ := by
  unfold chargeSlice
  by_cases h:t∈Ioc (0:ℝ) (M.clip a.1)
  · rw [indicator_of_mem h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (M.width_nn _)) (norm_nonneg _)))
  · rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

theorem temporal_fourier (a:Address) (n:LiftIndex) (ν:ℝ) :
    intervalAmplitude 0 M.T (M.chargeSlice p k a) ν=M.sourceWave p a n (k,ν) none := by
  have h:=M.clip_in a.1
  have d:Ioc (0:ℝ) M.T ∩ Ioc 0 (M.clip a.1)=Ioc 0 (M.clip a.1):=
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right h.2)
  rw [intervalAmplitude,intervalIntegral.integral_of_le M.ht.le]
  simp only [chargeSlice,←Set.indicator_mul_left _ _ (UV.openingFourierWave ν),mul_assoc]
  rw [setIntegral_indicator measurableSet_Ioc,d,integral_const_mul,
    ←intervalIntegral.integral_of_le h.1]
  change M.electricFactor k a*M.primitive p (M.clip a.1) (k,ν)=_
  simp only [sourceWave,face,tip,halfG,Bool.false_eq_true,if_false,electricFactor]
  split <;> ring

end Model

end UV.OpticalMoment
