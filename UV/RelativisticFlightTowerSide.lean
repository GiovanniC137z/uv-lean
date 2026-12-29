import UV.RelativisticFlightTowerPieces
import UV.RelativisticFlightTowerHard

/-! Each Fourier mode has exactly two ends, including any external tests. The gain is fixed only after forming the whole graph. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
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
variable (D:Hop)

abbrev Test:=UV.OpticalMoment.Packet
theorem pair_finite {u:ℝ} (h:0<u) (a b:Test):
    (∫⁻ z,packet M u a z*packet M u b z ∂photonLaw)<⊤:=by
  have c (z:Photon):packet M u a z*packet M u b z≤packet M u a z^2+packet M u b z^2:=by
    rw [sq,sq]
    rcases le_total (packet M u a z) (packet M u b z) with e|e
    · exact (mul_le_mul' e le_rfl).trans (le_add_left le_rfl)
    exact (mul_le_mul' le_rfl e).trans (le_add_right le_rfl)
  refine lt_of_le_of_lt (lintegral_mono c) ?_
  rw [lintegral_add_left ((packet_m M u a).pow_const 2)]
  exact ENNReal.add_lt_top.mpr ⟨packet_finite M h a,packet_finite M h b⟩

variable (a:Fin n→Test) (l:List (Fin n))
theorem flight_side (s:List (Fin n)) (e:exactList (s++l)) (u:ℝ) (z:Modes Photon n) :
    ENNReal.ofReal (Fee.subtotal M u z s) * ‖packetRow a l z‖ₑ≤
      ∏ i,packet M u (a i) (z i) := by
  let G (i:Fin n):=packet M u (a i) (z i)
  have b:ENNReal.ofReal (Fee.subtotal M u z s)≤(s.map G).prod:=by
    clear e
    induction s with
    | nil=>simp [Fee.subtotal]
    | cons i s ih=>
      rw [show Fee.subtotal M u z (i::s)=cover M u (z i)*Fee.subtotal M u z s by
        simp [Fee.subtotal],ENNReal.ofReal_mul (roof_nn ..),List.map_cons,List.prod_cons]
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

end Visits
end Tower
end Model
end UV.OpticalMoment
