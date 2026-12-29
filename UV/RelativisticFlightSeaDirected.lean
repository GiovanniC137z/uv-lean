import UV.RelativisticFlightSeaMatrix

/-! Marked one-sided flights with arbitrary end times. Exterior time is retained with the true massive rates. The two signs are exactly the signs of the one-sided particle and hole slots. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}

structure Transit (n:ℕ) where
  marks:List (M.FlightEnd n)
  negative:Bool
  reverse:Bool
  first:M.Shot n→S
  mode:M.Shot n→S
  last:M.Shot n→S
  a:Measurable first
  b:Measurable mode
  c:Measurable last

def timeGate (i:Bool) (t s:ℝ):ℂ:=if i then (if t<s then -1 else 0) else (if s<t then 1 else 0)
theorem timeGate_m {X:Type} [MeasurableSpace X] {t s:X→ℝ} (i:Bool)
    (a:Measurable t) (b:Measurable s):Measurable (fun x=>timeGate i (t x) (s x)):=by
  unfold timeGate
  split
  · exact Measurable.ite (measurableSet_lt a b) measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt b a) measurable_const measurable_const

namespace Transit
variable {M} (F:M.Transit n)
def fee:=M.flightTicket 1 F.marks
def value (p:M.Shot n) (t s:ℝ):=timeGate F.negative t s*
  M.averageTrip F.marks F.reverse M.m t s (F.first p) (F.mode p) (F.last p) p.1.1.1 p.1.2.2

theorem meas {X:Type} [MeasurableSpace X] {z:X→M.Shot n} {t s:X→ℝ}
    (g:Measurable z) (a:Measurable t) (b:Measurable s):
    Measurable (fun x=>F.value (z x) (t x) (s x)):=
  (timeGate_m _ a b).mul ((M.trip_m F.marks F.reverse (m:=fun _=>M.m) measurable_const
    (a.comp measurable_fst) (b.comp measurable_fst) (F.a.comp (g.comp measurable_fst))
    (F.b.comp (g.comp measurable_fst)) (F.c.comp (g.comp measurable_fst))
    (g.fst.fst.fst.comp measurable_fst) (g.fst.snd.snd.comp measurable_fst)
    measurable_snd).stronglyMeasurable.integral_prod_right'.measurable)

theorem bound (p:M.Shot n) (h:M.ready p.1) (t s:ℝ):
    ‖F.value p t s‖≤M.tollOf F.fee p.1 h:=by
  rw [value,norm_mul]
  have c:‖timeGate F.negative t s‖≤1:=by unfold timeGate;split_ifs <;>simp
  apply (mul_le_of_le_one_left (norm_nonneg _) c).trans
  refine (M.trip_avg F.marks F.reverse t s _ _ _ _ _ M.hm h.1 h.2).trans ?_
  exact mul_le_of_le_one_left (M.amount_nn ..) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.hm.le) (abs_nonneg _)))

def bare (M:Model) (n:ℕ) (i:Bool):M.Transit n where
  marks:=[]
  negative:=i
  reverse:=!i
  first p:=M.charged p.2
  mode p:=M.charged p.2
  last p:=M.charged p.2
  a:=(measurable_of_countable M.charged).comp measurable_snd
  b:=(measurable_of_countable M.charged).comp measurable_snd
  c:=(measurable_of_countable M.charged).comp measurable_snd

theorem empty (p:M.Shot n) (i:Bool) (t s:ℝ):
    (bare M n i).value p t s=(M.particle p.2).directSlot i t s:=by
  simp only [value,bare,averageTrip,M.no_insertion (!i) M.hm,directSlot,bareSlot_explicit]
  cases i
  · simp only [timeGate,Bool.false_eq_true,if_false]
    split
    · rename_i h
      rw [one_mul,abs_of_neg (sub_neg.mpr h),neg_neg,show s-t= -(t-s) by ring]
      simp [timeSlots,particle,mul_comm];congr 1;ring
    rw [zero_mul]
  · simp only [timeGate,if_true]
    split
    · rename_i h
      rw [abs_of_pos (sub_pos.mpr h),show -(s-t)=t-s by ring]
      simp [timeSlots,particle,mul_comm]
    rw [zero_mul]
end Transit

end Model

end UV.OpticalMoment
