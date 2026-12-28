import UV.OpticalEndpointHopPrepare

/-! The charged transition, after factoring out its own ground energy, returns exactly the same radial observation. This identity holds for every bounded measurable nonnegative terminal test. -/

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

def endWeight (p:RadialHistory T) := exp (T*(a.e-energy))*f.incoming p

def density (p:RadialHistory T) := f.endWeight p*f.f (p.val T)

def charged := (neutralContinuousRadialLaw ht).withDensity (fun p=>ENNReal.ofReal (f.density p))

include ht in
theorem endWeight_m : Measurable (@endWeight T j a f) :=
  measurable_const.mul (f.incoming_m ht)

include ht in
theorem density_m : Measurable (@density T j a f) := (f.endWeight_m ht).mul (f.m.comp (observe _))

include ht in
theorem endWeight_nn (p:RadialHistory T) : 0≤f.endWeight p :=
  mul_nonneg (exp_nonneg _) (f.incoming_cap ht p).1

include ht in
theorem density_nn (p:RadialHistory T) : 0≤f.density p :=
  mul_nonneg (f.endWeight_nn ht p) (f.cap _).1

variable {H:ℝ→ℝ} (m:Measurable H) {D:ℝ} (b:∀ r,H r∈Icc 0 D)
include m b in
theorem end_identity :
    (∫ p,H (p.val T)*f.endWeight p ∂neutralContinuousRadialLaw ht)=∫ r,H r*f.f r ∂law := by
  simp_rw [endWeight,mul_left_comm (H _) (exp (T*(a.e-energy)))]
  rw [integral_const_mul,f.free_transition ht m b,←mul_assoc,←exp_add,
    show T*(a.e-energy)+T*(energy-a.e)=0 by ring,exp_zero,one_mul]

include m b in
theorem end_test :
    (∫⁻ p,ENNReal.ofReal (H (p.val T))*ENNReal.ofReal (f.endWeight p)
      ∂neutralContinuousRadialLaw ht) =
    ∫⁻ r,ENNReal.ofReal (H r)*ENNReal.ofReal (f.f r) ∂law := by
  letI:=neutral_continuous_radial_probability ht
  have i : Integrable (fun r=>H r*f.f r) law := by
    apply Integrable.of_bound (C:=D*f.C) (m.mul f.m).aestronglyMeasurable
    exact ae_of_all _ fun r=>by
      rw [Real.norm_of_nonneg (mul_nonneg (b r).1 (f.cap r).1)]
      exact mul_le_mul (b r).2 (f.cap r).2 (f.cap r).1 ((b r).1.trans (b r).2)
  have k : Integrable (fun p:RadialHistory T=>H (p.val T)*f.endWeight p)
      (neutralContinuousRadialLaw ht) := by
    apply Integrable.of_bound (C:=D*(exp (T*(a.e-energy))*f.C))
      ((m.comp (observe _)).mul (f.endWeight_m ht)).aestronglyMeasurable
    exact ae_of_all _ fun p=>by
      rw [Function.comp_apply,Real.norm_of_nonneg (mul_nonneg (b _).1 (f.endWeight_nn ht p))]
      exact mul_le_mul (b _).2 (mul_le_mul_of_nonneg_left (f.incoming_cap ht p).2
        (exp_nonneg _)) (f.endWeight_nn ht p) ((b (p.val T)).1.trans (b (p.val T)).2)
  have e:=congrArg ENNReal.ofReal (f.end_identity ht m b)
  rw [ofReal_integral_eq_lintegral_ofReal k (ae_of_all _ fun p=>
    mul_nonneg (b _).1 (f.endWeight_nn ht p)),ofReal_integral_eq_lintegral_ofReal i
      (ae_of_all _ fun r=>mul_nonneg (b _).1 (f.cap r).1)] at e
  simpa only [ENNReal.ofReal_mul (b _).1] using e

end Profile

end Hopping

end UV.OpticalMoment
