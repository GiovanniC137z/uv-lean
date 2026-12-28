import UV.OpticalEndpointOrderedResult
import UV.PairDiracRepairSpaceTests

/-! Spatial endpoint tests in unit-period coordinates on each axis. Parseval admits even L² packets, with independent momentum translations at the incoming and outgoing ends. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open UV.FixedShell

def chargedPacket (outgoing : Bool) (v : Space) : Profile where
  f k := if outgoing then conj ((sampled v).val k) else (sampled v).val k
  square := by
    cases outgoing <;> simpa using (sampled v).square

theorem charged_packet_plane (outgoing : Bool) (v : Space) (k : Site) :
    (chargedPacket outgoing v).f k=
      if outgoing then conj (UnitAddTorus.mFourierCoeff v k) else UnitAddTorus.mFourierCoeff v k := by
  simp [chargedPacket,sampled_value]

theorem charged_packet_price (outgoing : Bool) (v : Space) :
    (chargedPacket outgoing v).mass ≤ ‖v‖^2 := by
  cases outgoing <;> simpa [Profile.mass,chargedPacket,Test.cost] using sampled_cost v

variable {X : Type} [MeasurableSpace X] {n : ℕ}

theorem physical_open (v w : Space) (a b : M.Translation X n) :
    M.Route X n true [] [] (Measure.dirac ()) (fun q=>
      conj (UnitAddTorus.mFourierCoeff v (a.e q.1 q.2.2))*
        UnitAddTorus.mFourierCoeff w (b.e q.1 q.2.2)) := by
  have h:=Route.tested (chargedPacket true v) (chargedPacket false w) a b
  unfold packets at h
  simpa only [charged_packet_plane,if_true,Bool.false_eq_true,if_false] using h

end Model

end UV.OpticalMoment
