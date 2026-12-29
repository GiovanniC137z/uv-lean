import UV.RelativisticFlightPair

/-! Exact two-sided incidence matching pays one power of the common integrated photon envelope per line. -/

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

variable (a c:Fin n→Packet) (l r:List (Fin n))
    (e:M.FlightPiece P μ F) (d:exactList (P.left++l)) (g:exactList (P.right++r))

include e d g in
omit [SFinite μ] in
theorem flight_joint :
    M.JointPiece (M.flightPacketPrice P) μ (M.testedValue a c l r F) := by
  refine ⟨M.flight_value_m a c l r e,?_⟩
  intro q w hp h
  let L:=M.testedFlightRay q.1 hp h
  let f (i:Fin n) (x:Photon):=L (a i) x*L (c i) x
  have m (i:Fin n):Measurable (f i):=(M.flight_mono q.1 hp h _).mul (M.flight_mono q.1 hp h _)
  refine le_trans (b:=∫⁻ z,ENNReal.ofReal (P.rate q.1)*(∏ i,f i (z i)) ∂tuples photonLaw n) ?_ ?_
  · apply lintegral_mono
    intro z
    simp only [testedValue,enorm_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
    refine (mul_le_mul' le_rfl (e.abs (q,w,z) ⟨hp,h⟩)).trans ?_
    rw [invoice,amount,ENNReal.ofReal_mul (mul_nonneg (P.paid.2.1 _) (M.flightSubtotal_nn ..)),
      ENNReal.ofReal_mul (P.paid.2.1 _)]
    simp only [f,Finset.prod_mul_distrib]
    refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul'
      (M.flight_side a l P.left d _ hp h z) (M.flight_side c r P.right g _ hp h z)))
    dsimp only
    exact le_of_eq (by ac_rfl)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,independent photonLaw f m,flightPacketPrice,
    ENNReal.ofReal_mul (P.paid.2.1 _),
    ENNReal.ofReal_pow (add_nonneg (M.flightRoof_afford.2.1 _) zero_le_one)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ)
    (f:=fun i:Fin n=>∫⁻ z,f i z ∂photonLaw)
    (g:=fun _=>ENNReal.ofReal (M.flightRoofRate q.1+1))
    (fun i _=>M.flight_pair q.1 hp h (a i) (c i))

end Model

end UV.OpticalMoment
