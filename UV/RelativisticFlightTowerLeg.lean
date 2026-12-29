import UV.RelativisticFlightTowerAveragePath
import UV.RelativisticFlightTowerRate

/-! One marked directed flight with arbitrary momentum routings, and the exact direct propagator obtained when it has no marks. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

abbrev Shot (n:ℕ):=Modes Photon n × Site
structure Leg (M:Model) (n:ℕ) where
  marks:List (M.FlightEnd n)
  negative:Bool
  reverse:Bool
  first:Shot n→S
  mode:Shot n→S
  last:Shot n→S
  a:Measurable first
  b:Measurable mode
  c:Measurable last

namespace Leg
variable {M} (A:Leg M n) (D:Hop)
def fee:=bill M 1 A.marks
def value (p:Shot n) (t s:ℝ) (i:State):=timeGate A.negative t s*
  average M A.marks A.reverse (D.mass M i) t s (A.first p) (A.mode p) (A.last p) p.1

theorem meas {Y:Type} [MeasurableSpace Y] {z:Y→Shot n} {t s:Y→ℝ}
    (g:Measurable z) (a:Measurable t) (b:Measurable s) (i:State):
    Measurable (fun x=>A.value D (z x) (t x) (s x) i):=
  (timeGate_m _ a b).mul ((trip_m M A.marks A.reverse (m:=fun _=>D.mass M i) measurable_const
    (a.comp measurable_fst) (b.comp measurable_fst) (A.a.comp (g.comp measurable_fst))
    (A.b.comp (g.comp measurable_fst)) (A.c.comp (g.comp measurable_fst))
    (g.fst.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'.measurable)

theorem meas_state {Y:Type} [MeasurableSpace Y] {z:Y→Shot n} {t s:Y→ℝ} {i:Y→State}
    (g:Measurable z) (a:Measurable t) (b:Measurable s) (c:Measurable i):
    Measurable (fun x=>A.value D (z x) (t x) (s x) (i x)):=by
  have e:Measurable (fun q:Y × State=>A.value D (z q.1) (t q.1) (s q.1) q.2):=
    measurable_from_prod_countable_left fun j=>A.meas D g a b j
  exact e.comp (measurable_id.prodMk c)

theorem price (p:Shot n) (t s:ℝ) (i:State) {a:ℝ} (h:0<a) (y:a≤A.fee.gain):
    ‖A.value D p t s i‖≤A.fee.due M a p.1:=by
  rw [value,norm_mul]
  have c:‖timeGate A.negative t s‖≤1:=by unfold timeGate;split_ifs <;>simp
  apply (mul_le_of_le_one_left (norm_nonneg _) c).trans
  refine (trip_avg M A.marks A.reverse t s _ _ _ _ (D.mass_pos M i) h y).trans ?_
  exact mul_le_of_le_one_left (Fee.paid ..) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (D.mass_pos M _).le) (abs_nonneg _)))

def bare (M:Model) (n:ℕ) (i:Bool):Leg M n where
  marks:=[]
  negative:=i
  reverse:=!i
  first p:=M.charged p.2
  mode p:=M.charged p.2
  last p:=M.charged p.2
  a:=(measurable_of_countable M.charged).comp measurable_snd
  b:=(measurable_of_countable M.charged).comp measurable_snd
  c:=(measurable_of_countable M.charged).comp measurable_snd

theorem empty (M:Model) (p:Shot n) (i:Bool) (t s:ℝ) (j:State):
    (bare M n i).value D p t s j=((D.rates M (M.charged p.2)).band j).directSlot i t s:=by
  simp only [value,bare,average,no_insertion M (!i) (D.mass_pos M j),directSlot,bareSlot_explicit]
  cases i
  · simp only [timeGate,Bool.false_eq_true,if_false]
    split
    · rename_i h
      rw [one_mul,abs_of_neg (sub_neg.mpr h),neg_neg,show s-t= -(t-s) by ring]
      simp [timeSlots,Rates.band,Hop.rates,mul_comm];congr 1;ring
    rw [zero_mul]
  · simp only [timeGate,if_true]
    split
    · rename_i h
      rw [abs_of_pos (sub_pos.mpr h),show -(s-t)=t-s by ring]
      simp [timeSlots,Rates.band,Hop.rates,mul_comm]
    rw [zero_mul]
end Leg

end Visits
end Tower
end Model
end UV.OpticalMoment
