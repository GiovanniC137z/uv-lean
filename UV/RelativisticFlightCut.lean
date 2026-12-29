import UV.RelativisticFlightAnchor

/-! The trace cut retains the complete discrete momentum and all heat fractions. A non-anchor pays a time integral independently of the momentum carried across it. -/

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

namespace HeatHop
variable {M} (A:M.HeatHop n)

abbrev closedLaw:=M.slab.prod (A.draw.prod (Measure.count (α:=Site)))
abbrev ordinaryLaw:=M.slab.prod A.draw
def anchorValue (y:M.Trial n→S) (u:M.Trial n) (p:ℝ × A.Fractions × Site):=
  A.raw u.1 u.2.2 p.1 (M.momentum p.2.2+y u) p.2.1

theorem anchor_integral {y:M.Trial n→S} (d:Measurable y):
    M.FlightPiece A.traceTicket A.closedLaw (A.anchorValue y):=by
  refine ⟨A.raw_m measurable_fst.fst measurable_fst.snd.snd measurable_snd.fst
    (((measurable_of_countable _).comp measurable_snd.snd.snd).add (d.comp measurable_fst))
    measurable_snd.snd.fst,fun u h=>?_⟩
  refine (lintegral_prod_le _).trans ?_
  rw [A.trace_value,←M.demand_total,←lintegral_const_mul _ (M.demand_m _).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ ((lintegral_const (μ:=A.draw) _).trans (by rw [measure_univ,mul_one])).le
  exact lintegral_mono (fun v=>A.trace_fee u h (Ioc_subset_Icc_self ht) (y u) v)

def insertHop (F:M.Trial n→X→ℂ) (k:M.Trial n × X→S)
    (u:M.Trial n) (p:X × ℝ × A.Fractions):=
  F u p.1*A.raw u.1 u.2.2 p.2.1 (k (u,p.1)) p.2.2

omit [SFinite μ] in
theorem add_hop (f:M.FlightPiece P μ F) {k:M.Trial n × X→S} (d:Measurable k):
    M.FlightPiece (P.join A.timeTicket) (μ.prod A.ordinaryLaw) (A.insertHop F k):=by
  have a:Measurable (fun z:M.Trial n × X × ℝ × A.Fractions=>(z.1,z.2.1)):=
    measurable_fst.prodMk measurable_snd.fst
  refine ⟨(f.m.comp a).mul (A.raw_m measurable_fst.fst measurable_fst.snd.snd
    measurable_snd.snd.fst (d.comp a) measurable_snd.snd.snd),fun u h=>?_⟩
  rw [invoice_join]
  refine (lintegral_prod_le _).trans (le_trans ?_ (mul_le_mul' (f.abs u h) le_rfl))
  rw [←lintegral_mul_const' _ _ (M.invoice_finite _ u h)]
  apply lintegral_mono
  intro y
  simp only [insertHop,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  apply mul_le_mul' le_rfl
  refine (lintegral_prod_le _).trans ?_
  rw [A.time_value,←M.demand_total,←lintegral_const_mul _ (M.demand_m _).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine le_trans ?_ ((lintegral_const (μ:=A.draw) _).trans (by rw [measure_univ,mul_one])).le
  exact lintegral_mono (fun v=>A.local_fee u h (Ioc_subset_Icc_self ht) (k (u,y)) v)

end HeatHop

end Model

end UV.OpticalMoment
