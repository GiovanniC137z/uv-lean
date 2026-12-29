import UV.RelativisticFlightPieces

/-! An open chain can start and end at arbitrary ℓ² Fourier packets. Their relative momentum translation is allowed to depend on all photon variables. This includes smooth probes without any derivative price. -/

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

structure FlightProbe where
  amp:Site→ℂ
  size:ℝ
  nn:0≤size
  square:(∑' k,‖amp k‖ₑ^2)≤(ENNReal.ofReal size)^2

namespace FlightProbe
def fromSeries (f:Site→ℂ) (h:Summable fun k=>‖f k‖^2):FlightProbe where
  amp:=f
  size:=√(∑' k,‖f k‖^2)
  nn:=sqrt_nonneg _
  square:=by
    rw [←ENNReal.ofReal_pow (sqrt_nonneg _),Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) h]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm,le_refl]

def pair {M:Model} (a b:FlightProbe) (y:M.Trial n→Site) (u:M.Trial n) (k:Site):=
  conj (a.amp (k+y u))*b.amp k

def probeTicket {M:Model} (a b:FlightProbe):M.Ticket n:=
    .fixed (a.size*b.size) (mul_nonneg a.nn b.nn)

theorem pair_piece {M:Model} (a b:FlightProbe) {y:M.Trial n→Site} (e:Measurable y):
    M.FlightPiece (a.probeTicket b) Measure.count (a.pair b y):=by
  refine ⟨(Complex.continuous_conj.measurable.comp ((measurable_of_countable a.amp).comp
    (measurable_snd.add (e.comp measurable_fst)))).mul
      ((measurable_of_countable b.amp).comp measurable_snd),fun u h=>?_⟩
  rw [invoice,probeTicket,M.amount_fixed,ENNReal.ofReal_mul a.nn]
  have r (k):‖a.pair b y u k‖ₑ=‖a.amp (k+y u)‖ₑ*‖b.amp k‖ₑ:=by
    rw [pair,enorm_mul,←ofReal_norm_eq_enorm (conj _),Complex.norm_conj,ofReal_norm_eq_enorm]
  simp_rw [r]
  apply two_squares (measurable_of_countable _) (measurable_of_countable _)
  · rw [lintegral_count];exact ((Equiv.addRight (y u)).tsum_eq (fun k=>‖a.amp k‖ₑ^2)).le.trans a.square
  rw [lintegral_count];exact b.square
end FlightProbe

def restrictedFlight (D:M.Trial n × X→ℂ) (F:M.Trial n→X→ℂ) (u:M.Trial n) (x:X):=
  D (u,x)*F u x

omit [SFinite μ] in
theorem flight_restrict (h:M.FlightPiece P μ F) {D:M.Trial n × X→ℂ} (e:Measurable D)
    (r:∀ x,‖D x‖≤1):M.FlightPiece P μ (M.restrictedFlight D F):=by
  refine ⟨e.mul h.m,fun u g=>(lintegral_mono fun x=>?_).trans (h.abs u g)⟩
  simp only [restrictedFlight,enorm_mul]
  apply mul_le_of_le_one_left'
  rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_le_one]
  exact r _

end Model

end UV.OpticalMoment
