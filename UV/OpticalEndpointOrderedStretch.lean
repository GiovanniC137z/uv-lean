import UV.OpticalEndpointOrderedJoint
import UV.OpticalEndpointHopMasks

/-! Every uninterrupted string of scaled or unscaled scalar hoppings is a legal segment. Multiplying back the duration bill gives the actual string for every length. -/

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


open Hopping

theorem ordered_price (hb:M.E.b=0) (p:M.Path) (x:Spatial)
    {φ:ℝ→ℂ} (u:∀ t,‖φ t‖=1) (t:ℝ) :
    ‖M.drive p x φ t‖≤|M.g| := by
  rw [M.drive_norm _ _ u,symbol,hb,pow_zero,mul_one,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg M.hk.le (sq_nonneg _))) (sq_nonneg _))


variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {k:Ω→Site}
    {φ:Ω→ℝ→ℂ} {t s:Ω→ℝ} {z:Ω→Tape}

def timeStretch (hb:M.E.b=0) (hp:Measurable p) (hk:Measurable k)
    (m:Measurable (Function.uncurry φ)) (u:∀ x r,‖φ x r‖=1)
    (i j:Bool) (ht:Measurable t) (hs:Measurable s) (hz:Measurable z) : M.Mask p :=
  Mask.fixed p (fun x=>M.timeSlots.paidHops (M.field (p x) (φ x) (k x)) i j (t x) (s x) (z x))
    (M.timeSlots.paid_m (M.field_m hp hk m) i j ht hs hz) zero_le_one
    (fun x=>M.timeSlots.paid_unit (M.ordered_price hb _ _ (u x)) _ _ _ _ _)

theorem timeStretch_exact (hb:M.E.b=0) (hp:Measurable p) (hk:Measurable k)
    (m:Measurable (Function.uncurry φ)) (u:∀ x r,‖φ x r‖=1)
    (i j:Bool) (ht:Measurable t) (hs:Measurable s) (hz:Measurable z) (x:Ω) :
    (M.timeSlots.tapeCost (z x):ℂ)*(M.timeStretch hb hp hk m u i j ht hs hz).value x=
      M.timeSlots.hops (M.field (p x) (φ x) (k x)) i j (t x) (s x) (z x) :=
  M.timeSlots.paid_exact (M.ordered_price hb _ _ (u x)) i j _ _ _

end Model

end UV.OpticalMoment
