import UV.RelativisticFlightTowerEndCost

/-! Repeated Cauchy–Schwarz on one path with its own jump marks. A self-contraction of two ends on the same path is included. -/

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

def bill (M:Model) {n:ℕ}:ℕ→List (M.FlightEnd n)→Fee n
  | _,[]=>.empty
  | q,d::l=>(toll M q d).join (bill M (2*q) l)

def fields (l:List (M.FlightEnd n)) (rev:Bool) (s u:ℝ)
    (z:Modes Photon n) (f:Flight.Track):=(l.map fun d=>attached M rev d s u z f).prod

theorem fields_m (l:List (M.FlightEnd n)) (rev:Bool)
    {Y:Type} [MeasurableSpace Y] {z:Y→Modes Photon n} {s u:Y→ℝ}
    {f:Y→Flight.Track} (b:Measurable s) (c:Measurable u) (r:Measurable z) (e:Measurable f):
    Measurable (fun y=>fields M l rev (s y) (u y) (z y) (f y)):=by
  induction l with
  | nil=>exact measurable_const
  | cons d l ih=>exact (attached_m M rev d b c r e).mul ih

theorem shared (l:List (M.FlightEnd n)) (rev:Bool) {s u m a:ℝ}
    (hm:0<m) (z:Modes Photon n) {q:ℕ} (hq:0<q) (p:0<a) (y:a≤(bill M q l).gain):
    (∫⁻ f,‖fields M l rev s u z f‖ₑ^q ∂Flight.law m M.T)≤
      (ENNReal.ofReal ((bill M q l).due M a z))^q:=by
  induction l generalizing q with
  | nil=>simp [fields,bill,Fee.zero_ends]
  | cons d l ih=>
    have b:Measurable (attached M rev d s u z):=
      attached_m M rev d (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
        measurable_const measurable_const measurable_const measurable_id
    have c:Measurable (fields M l rev s u z):=
      fields_m M l rev (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
        measurable_const measurable_const measurable_const measurable_id
    have e (f):fields M (d::l) rev s u z f=attached M rev d s u z f*fields M l rev s u z f:=rfl
    simp_rw [e,enorm_mul,mul_pow]
    rw [bill,Fee.combine,ENNReal.ofReal_mul (Fee.paid ..),mul_pow]
    rw [bill] at y
    apply two_squares (b.enorm.pow_const q) (c.enorm.pow_const q)
    · simp_rw [←pow_mul,mul_comm q 2]
      exact marked_even M d rev hm z hq p (Fee.both y).1
    · simp_rw [←pow_mul,mul_comm q 2]
      exact ih (by omega) (Fee.both y).2

end Visits
end Tower
end Model
end UV.OpticalMoment
