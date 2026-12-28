import UV.OpticalEndpointHopDurations
import UV.ContinueOrderedCurrentOnsite

/-! The two oppositely directed onsite kernels keep the vacuum boundary conditions. Slot false denotes the forward, positive mass component of Flow.drive. Equal times are irrelevant for integrated bare intervals. -/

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

def bareSlot (i:Bool) (t s:ℝ) : ℂ :=
  orderedOnsiteDirected M.m 0 (fun _=>0) (!i) t s

theorem bareSlot_explicit (i:Bool) (t s:ℝ) :
    M.bareSlot i t s=
      if i then (if t<s then -(exp (M.m*(t-s)):ℂ) else 0)
      else (if s<t then (exp (-M.m*(t-s)):ℂ) else 0) := by
  cases i <;> simp [bareSlot,orderedOnsiteDirected,orderedOnsiteKernel]

theorem bareSlot_m {Ω:Type} [MeasurableSpace Ω] (i:Bool) {t s:Ω→ℝ}
    (ht:Measurable t) (hs:Measurable s) : Measurable (fun u=>M.bareSlot i (t u) (s u)) := by
  cases i <;> simp only [bareSlot_explicit,if_true,Bool.false_eq_true,if_false]
  · exact Measurable.ite (measurableSet_lt hs ht) (Complex.measurable_ofReal.comp
      (measurable_const.mul (ht.sub hs)).exp) measurable_const
  · exact Measurable.ite (measurableSet_lt ht hs) (Complex.measurable_ofReal.comp
      (measurable_const.mul (ht.sub hs)).exp).neg measurable_const

theorem bareSlot_le (i:Bool) (t s:ℝ) : ‖M.bareSlot i t s‖≤M.bareDecay t s :=
  orderedOnsite_directed_bound M.m _ _ _ _ _

def flipEntry (i:Bool) (w:ℂ) := if i then conj w else w

theorem generator_hop (w:ℂ) (z:Flow.Pair) :
    Flow.drive M.m w z =
      (-M.m*z.1 + flipEntry false w*z.2, flipEntry true w*z.1+M.m*z.2) := rfl

theorem scalar_price (hb:M.E.b=0) (p:M.Path) (x:Spatial)
    {φ:ℝ→ℂ} (u:∀ t,‖φ t‖=1) (t:ℝ) :
    ‖M.drive p x φ t‖≤|M.g| := by
  rw [M.drive_norm _ _ u,symbol,hb,pow_zero,mul_one,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg M.hk.le (sq_nonneg _))) (sq_nonneg _))

theorem flip_price (i:Bool) (w:ℂ) : ‖flipEntry i w‖=‖w‖ := by
  cases i <;> simp [flipEntry]

end Model

end UV.OpticalMoment
