import UV.RelativisticFlightTowerLeg
import UV.RelativisticFlightTowerRealized
import UV.RelativisticFlightSeaCash

/-! An ordered flight followed by a heat visit. A reversal conjugates the marked spin matrix and exchanges both internal indices. -/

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

abbrev Point:=ℝ × State
abbrev law (M:Model) (D:Hop):=M.spaceTime D.C.ν
abbrev Op (M:Model) (D:Hop):=D.Film M→L[ℂ]D.Film M

structure Ribbon (M:Model) (n:ℕ) where
  leg:Leg M n
  hop:Mark M n
  y:Modes Photon n→S
  meas:Measurable y
  adj:Bool

namespace Ribbon
variable {M} (A:Ribbon M n)
def fee:=A.leg.fee.join (A.hop.fee D)
def entry (p:Shot n) (x y:Point):=A.leg.value D p x.1 y.1 x.2*
  if A.adj then conj (A.hop.avg D p.1 y.1 (M.momentum p.2+A.y p.1) y.2 x.2)
  else A.hop.avg D p.1 y.1 (M.momentum p.2+A.y p.1) x.2 y.2

theorem entry_m {Y:Type} [MeasurableSpace Y] {p:Y→Shot n} {x y:Y→Point}
    (a:Measurable p) (b:Measurable x) (c:Measurable y):
    Measurable (fun u=>A.entry D (p u) (x u) (y u)):=by
  have h:=((measurable_of_countable M.momentum).comp a.snd).add (A.meas.comp a.fst)
  apply (A.leg.meas_state D a b.fst c.fst b.snd).mul
  split_ifs
  · exact Complex.continuous_conj.measurable.comp (A.hop.avg_m D a.fst c.fst h c.snd b.snd)
  exact A.hop.avg_m D a.fst c.fst h b.snd c.snd

theorem bound (p:Shot n) (x y:Point) {a:ℝ} (h:0<a) (u:a≤(A.fee D).gain):
    ‖A.entry D p x y‖≤(A.fee D).due M a p.1*A.hop.tails p.1 (A.y p.1) p.2:=by
  obtain ⟨v,w⟩:=Fee.both u
  rw [entry,norm_mul,fee,Fee.combine,mul_assoc]
  refine mul_le_mul (A.leg.price D p _ _ _ h v) ?_ (norm_nonneg _) (Fee.paid ..)
  split_ifs
  · rw [RCLike.norm_conj];exact A.hop.bound D _ _ _ _ _ h w _
  exact A.hop.bound D _ _ _ _ _ h w _

def kernel (p:Shot n):Bounded Point where
  val:=A.entry D p
  measurable:=A.entry_m D measurable_const measurable_fst measurable_snd
  bound:=(A.fee D).due M (A.fee D).gain p.1
  nonneg:=Fee.paid ..
  bounded x y:=(A.bound D p x y (A.fee D).pos le_rfl).trans
    (mul_le_of_le_one_right (Fee.paid ..) (A.hop.tails_le ..))

end Ribbon

end Visits
end Tower
end Model
end UV.OpticalMoment
