import UV.RelativisticFlightPieces

/-! The other end of each photon can be a unit L² test. Both incidences are retained through the countable momentum sum and the continuous carrier-frequency integral. -/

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

variable (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)
def testedFlightRay (a:Packet) (z:Photon) :=
  max (ENNReal.ofReal (M.flightRoof p hp h z)) ‖a.f z‖ₑ

theorem flight_mono (a:Packet) :
    Measurable (M.testedFlightRay p hp h a) :=
  ((M.flightRoof_m p hp h).ennreal_ofReal).max a.m.enorm

theorem flight_test_cost (a:Packet) :
    (∫⁻ z,(M.testedFlightRay p hp h a z)^2 ∂photonLaw)≤ENNReal.ofReal (M.flightRoofRate p+1) := by
  have f (z:Photon) : (M.testedFlightRay p hp h a z)^2 ≤
      ENNReal.ofReal (M.flightRoof p hp h z^2) + ‖a.f z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (M.flightRoof_nn ..),testedFlightRay]
    cases max_choice (ENNReal.ofReal (M.flightRoof p hp h z)) ‖a.f z‖ₑ with
    | inl e=>rw [e];exact le_add_right le_rfl
    | inr e=>rw [e];exact le_add_left le_rfl
  refine (lintegral_mono f).trans ?_
  rw [lintegral_add_left ((M.flightRoof_m p hp h).pow_const (2:ℕ)).ennreal_ofReal,
    ENNReal.ofReal_add (M.flightRoof_afford.2.1 p) zero_le_one,ENNReal.ofReal_one]
  exact add_le_add (M.flightRoof_cost p hp h) a.paid

theorem flight_pair (a b:Packet) :
    (∫⁻ z,M.testedFlightRay p hp h a z*M.testedFlightRay p hp h b z ∂photonLaw)≤
      ENNReal.ofReal (M.flightRoofRate p+1) := by
  let R:=ENNReal.ofReal (M.flightRoofRate p+1)
  have w : (R^((2:ℝ)⁻¹))^2=R:=by
    simpa using ENNReal.rpow_inv_natCast_pow (n:=2) (by decide) R
  exact (two_squares (M.flight_mono p hp h a) (M.flight_mono p hp h b)
    ((M.flight_test_cost p hp h a).trans_eq w.symm)
    ((M.flight_test_cost p hp h b).trans_eq w.symm)).trans_eq ((sq _).symm.trans w)


variable (a c:Fin n→Packet) (l r:List (Fin n))
theorem flight_side (s:List (Fin n)) (e:exactList (s++l)) (p:M.Path)
    (hp:M.inside p) (h:Gap.envelope p≠⊤) (z:Modes Photon n) :
    ENNReal.ofReal (M.flightSubtotal p hp h z s) * ‖packetRow a l z‖ₑ≤
      ∏ i,M.testedFlightRay p hp h (a i) (z i) := by
  let G (i:Fin n):=M.testedFlightRay p hp h (a i) (z i)
  have b:ENNReal.ofReal (M.flightSubtotal p hp h z s)≤(s.map G).prod:=by
    clear e
    induction s with
    | nil=>simp [flightSubtotal]
    | cons i s ih=>
      rw [show M.flightSubtotal p hp h z (i::s)=M.flightRoof p hp h (z i)*M.flightSubtotal p hp h z s by
        simp [flightSubtotal],ENNReal.ofReal_mul (M.flightRoof_nn ..),List.map_cons,List.prod_cons]
      exact mul_le_mul' (le_max_left _ _) ih
  have d:‖packetRow a l z‖ₑ≤(l.map G).prod:=by
    clear e
    induction l with
    | nil=>simp [packetRow]
    | cons i l ih=>
      rw [show packetRow a (i::l) z=(a i).f (z i)*packetRow a l z by simp [packetRow],
        enorm_mul,List.map_cons,List.prod_cons]
      exact mul_le_mul' (le_max_right _ _) ih
  refine (mul_le_mul' b d).trans_eq ?_
  rw [←List.prod_append,←List.map_append,(List.Perm.map _ e).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl


omit [SFinite μ] in
theorem flight_value_m (e:M.FlightPiece P μ F) :
    Measurable (Function.uncurry (M.testedValue a c l r F)) :=
  (((packetRow_m a l).comp measurable_fst.snd.snd).mul
    ((packetRow_m c r).comp measurable_fst.snd.snd)).mul e.m

def flightPacketPrice (P:M.Ticket n) (p:M.Path) := P.rate p*(M.flightRoofRate p+1)^n
theorem flightPacket_paid (P:M.Ticket n) : M.Affordable (M.flightPacketPrice P) :=
  P.paid.mul ((M.flightRoof_afford.add (M.fixed_afford zero_le_one)).pow n)

end Model

end UV.OpticalMoment
