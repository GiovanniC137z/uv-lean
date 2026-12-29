import UV.OpticalEndpointBundlePairing

/-! External photon ends can be arbitrary normalized square-integrable packets. Taking the maximum retains the incidence of every internal or tested end. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
variable {n:ℕ}


variable (V:ℝ) (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

def testedRay (a:Packet) (z:Photon) :=
  max (ENNReal.ofReal (M.ray V p hp h z)) ‖a.f z‖ₑ

theorem tested_mono (a:Packet) :
    Measurable (M.testedRay V p hp h a) :=
  ((M.ray_m V p hp h).ennreal_ofReal).max a.m.enorm

theorem tested_cost (v:0<V) (a:Packet) :
    (∫⁻ z,(M.testedRay V p hp h a z)^2 ∂photonLaw)≤ENNReal.ofReal (M.rayBill V p+1) := by
  have f (z:Photon) : (M.testedRay V p hp h a z)^2 ≤
      ENNReal.ofReal (M.ray V p hp h z^2) + ‖a.f z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (M.ray_nn ..),testedRay]
    cases max_choice (ENNReal.ofReal (M.ray V p hp h z)) ‖a.f z‖ₑ with
    | inl e=>rw [e];exact le_add_right le_rfl
    | inr e=>rw [e];exact le_add_left le_rfl
  refine (lintegral_mono f).trans ?_
  rw [lintegral_add_left ((M.ray_m V p hp h).pow_const (2:ℕ)).ennreal_ofReal,
    ENNReal.ofReal_add ((M.ray_afford V v).2.1 p) zero_le_one,ENNReal.ofReal_one]
  exact add_le_add (M.ray_cost V p hp h v) a.paid

theorem tested_pair (v:0<V) (a b:Packet) :
    (∫⁻ z,M.testedRay V p hp h a z*M.testedRay V p hp h b z ∂photonLaw)≤
      ENNReal.ofReal (M.rayBill V p+1) := by
  let R:=ENNReal.ofReal (M.rayBill V p+1)
  have w : (R^((2:ℝ)⁻¹))^2=R:=by
    simpa using ENNReal.rpow_inv_natCast_pow (n:=2) (by decide) R
  exact (two_squares (M.tested_mono V p hp h a) (M.tested_mono V p hp h b)
    ((M.tested_cost V p hp h v a).trans_eq w.symm)
    ((M.tested_cost V p hp h v b).trans_eq w.symm)).trans_eq ((sq _).symm.trans w)

def packetRow (a:Fin n→Packet) (l:List (Fin n)) (z:Modes Photon n) :=
  (l.map fun i=>(a i).f (z i)).prod

theorem packetRow_m (a:Fin n→Packet) (l:List (Fin n)) : Measurable (packetRow a l) := by
  induction l with
  | nil=>exact measurable_const
  | cons i l ih=>exact ((a i).m.comp (measurable_pi_apply i)).mul ih

end Model

end UV.OpticalMoment
