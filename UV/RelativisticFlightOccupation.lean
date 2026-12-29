import UV.RelativisticFlightCovering
import UV.RelativisticFlightReadout

/-! Occupation mark on any subinterval. Its deterministic primitive is the difference of two measured primitives at the actual depths. The constant spatial mode vanishes exactly. -/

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

def chargeAt (P:M.Path) (s u:ℝ) (z:Photon) (t:ℝ):=
    M.gateAt P s u z t / (‖M.momentum z.1‖:ℂ)
def flightCharge (P:M.Path) (s u:ℝ) (z:Photon):=
    Flight.temporal M.T (M.momentum z.1) (M.chargeAt P s u z)

variable {P:M.Path} {s u:ℝ} {z:Photon}

theorem charge_meas {Y:Type*} [MeasurableSpace Y] {p:Y→M.Path} {s u t:Y→ℝ} {z:Y→Photon}
    (a:Measurable p) (b:Measurable s) (c:Measurable u) (d:Measurable z) (e:Measurable t):
    Measurable (fun y=>M.chargeAt (p y) (s y) (u y) (z y) (t y)):=
  (M.gateAt_m a e d b c).div (Complex.continuous_ofReal.measurable.comp (M.waveNumber d))

theorem chargeAt_m (P:M.Path) (s u:ℝ) (z:Photon):Measurable (M.chargeAt P s u z):=
  M.charge_meas (p:=fun _=>P) (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
    measurable_const measurable_const measurable_const measurable_const measurable_id

theorem chargeAt_i (P:M.Path) (s u:ℝ) (z:Photon):Integrable (M.chargeAt P s u z) M.slab:=by
  apply Integrable.of_bound (M.chargeAt_m P s u z).aestronglyMeasurable
    (1/‖(‖M.momentum z.1‖:ℂ)‖)
  filter_upwards with t
  rw [chargeAt,norm_div];exact div_le_div_of_nonneg_right (M.gateAt_unit ..) (norm_nonneg _)

theorem flightSample_int (P:M.Path) (z:Photon) (s u:ℝ):
    IntervalIntegrable (M.sampleAt P z) volume s u:=by
  have i:IntegrableOn (M.sampleAt P z) (Ioc (min s u) (max s u)):=
    Integrable.of_bound (M.flightSample_m (p:=fun _=>P) measurable_const measurable_id
      (z:=fun _=>z) measurable_const).aestronglyMeasurable 1 (.of_forall (M.flightSample_unit P z))
  exact intervalIntegrable_iff.mpr i

theorem gate_int (s:ℝ) (hu:u≤M.T) (t:ℝ) (P:M.Path) (z:Photon):
    Flight.primitive M.T (M.chargeAt P s u z) t=
      (M.primitive P (max u (max t s)) z-M.primitive P (max t s) z)/(‖M.momentum z.1‖:ℂ):=by
  simp only [Flight.primitive,chargeAt,integral_div,gateAt]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc,min_eq_left hu,max_comm s]
  change (∫ x in Ioc (max t s) u,M.sampleAt P z x)/_=
    ((∫ x in (0:ℝ)..max u (max t s),M.sampleAt P z x)-
      (∫ x in (0:ℝ)..max t s,M.sampleAt P z x))/_
  rcases le_total u (max t s) with l|l
  · rw [max_eq_right l,Ioc_eq_empty_of_le l,setIntegral_empty,sub_self]
  rw [max_eq_left l,←intervalIntegral.integral_of_le l,
    ←intervalIntegral.integral_add_adjacent_intervals
      (M.flightSample_int P z 0 (max t s)) (M.flightSample_int P z (max t s) u),add_sub_cancel_left]

end Model

end UV.OpticalMoment
