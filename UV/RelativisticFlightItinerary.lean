import UV.RelativisticFlightTripCost
import UV.RelativisticFlightPieces

/-! The endpoints of the next flight may depend on the retained heat times, routing momenta and all previously sampled variables. Each such segment takes its own independent trajectory. -/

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
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q:M.Ticket n} {F:M.Trial n→X→ℂ} {G:M.Trial n→Y→ℂ}

structure Itinerary (n:ℕ) (X:Type) [MeasurableSpace X] where
  rev:Bool
  marks:List (M.FlightEnd n)
  start:M.Trial n × X→ℝ
  finish:M.Trial n × X→ℝ
  first:M.Trial n × X→S
  mode:M.Trial n × X→S
  last:M.Trial n × X→S
  a:Measurable start
  b:Measurable finish
  c:Measurable first
  d:Measurable mode
  e:Measurable last

namespace Itinerary
variable {M} (D:M.Itinerary n X)
def follow (F:M.Trial n→X→ℂ) (u:M.Trial n) (x:X × Flight.Track):=
  F u x.1*M.markedTrip D.marks D.rev M.m (D.start (u,x.1)) (D.finish (u,x.1))
    (D.first (u,x.1)) (D.mode (u,x.1)) (D.last (u,x.1)) u.1.1 u.2.2 x.2

omit [SFinite μ] in
theorem price (f:M.FlightPiece P μ F):
    M.FlightPiece (P.join (M.flightTicket 1 D.marks)) (μ.prod (Flight.law M.m M.T)) (D.follow F):=by
  have a:Measurable (fun z:M.Trial n × X × Flight.Track=>(z.1,z.2.1)):=
    measurable_fst.prodMk measurable_snd.fst
  refine ⟨(f.m.comp a).mul (M.trip_m D.marks D.rev (m:=fun _=>M.m) measurable_const
    (D.a.comp a) (D.b.comp a) (D.c.comp a) (D.d.comp a) (D.e.comp a)
    measurable_fst.fst.fst measurable_fst.snd.snd measurable_snd.snd),fun u h=>?_⟩
  rw [invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_ (mul_le_mul' (f.abs u h) le_rfl))
  rw [←lintegral_mul_const' _ _ (M.invoice_finite _ u h)]
  apply lintegral_mono
  intro y
  simp only [follow,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  apply mul_le_mul' le_rfl
  refine (M.trip_cost D.marks D.rev _ _ _ _ _ _ _ M.hm h.1 h.2).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_left (M.amount_nn ..) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.hm.le) (abs_nonneg _)))

end Itinerary

end Model

end UV.OpticalMoment
