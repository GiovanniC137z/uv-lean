import UV.RelativisticFlightTowerSide

/-! One joint absolute integral in the spatial lattice, internal tower, slab frequencies and four-momenta of all photons. -/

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
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:Fee n}

variable {F:Modes Photon n→X→ℂ}
    (a c:Fin n→Test) (l r:List (Fin n))

def tested (F:Modes Photon n→X→ℂ) (p:Modes Photon n × X):=
  packetRow a l p.1*packetRow c r p.1*F p.1 p.2

omit [SFinite μ] in
theorem all_modes (e:Piece M P μ F) (d:exactList (P.left++l)) (g:exactList (P.right++r)):
    Integrable (tested a c l r F) ((tuples photonLaw n).prod μ):=by
  have k:Measurable (tested a c l r F):=
    (((packetRow_m a l).comp measurable_fst).mul ((packetRow_m c r).comp measurable_fst)).mul e.m
  refine ⟨k.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  let L:=packet M P.gain
  let f (i:Fin n) (x:Photon):=L (a i) x*L (c i) x
  have m (i:Fin n):Measurable (f i):=(packet_m M P.gain _).mul (packet_m M P.gain _)
  refine lt_of_le_of_lt (lintegral_prod_le _) ?_
  refine lt_of_le_of_lt (b:=∫⁻ z,ENNReal.ofReal P.coeff*(∏ i,f i (z i)) ∂tuples photonLaw n) ?_ ?_
  · apply lintegral_mono
    intro z
    simp only [tested,enorm_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
    refine (mul_le_mul' le_rfl (e.abs z _ P.pos le_rfl)).trans ?_
    rw [invoice,Fee.due,ENNReal.ofReal_mul (mul_nonneg P.nn (Fee.subtotal_nn ..)),
      ENNReal.ofReal_mul P.nn]
    simp only [f,Finset.prod_mul_distrib]
    refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul'
      (flight_side M a l P.left d P.gain z) (flight_side M c r P.right g P.gain z)))
    dsimp only [L]
    exact le_of_eq (by ac_rfl)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,independent photonLaw f m]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.prod_lt_top fun i _=>pair_finite M P.pos (a i) (c i))

end Visits
end Tower
end Model
end UV.OpticalMoment
