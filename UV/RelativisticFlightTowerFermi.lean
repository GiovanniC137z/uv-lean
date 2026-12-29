import UV.RelativisticFlightTowerIrreducible
import UV.RelativisticFlightTowerTotalLeak
import UV.RelativisticFlightTowerTransverse

/-! Both particle–hole switches are explicit. A positive band destroys an electron and a negative one creates it. The construction acts on the original torus Fock space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)
open Sea UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
local notation "sg" => UV.ThermalPair.Occupation.sign

def ordered (I:Type) [d:DecidableEq I]:LinearOrder I:=
  let r:=IsWellOrder.linearOrder (@WellOrderingRel I)
  { r with
    toDecidableEq:=d
    compare_eq_compareOfLessAndEq:=by
      rw [Subsingleton.elim d r.toDecidableEq]
      exact r.compare_eq_compareOfLessAndEq }

instance freeOrder:LinearOrder Free:=ordered Free
instance bandOrder:LinearOrder (D.Mode M):=ordered (D.Mode M)

abbrev Field:=Sea.F Free
abbrev Op:=Field→L[ℂ]Field

def electron (i:Free):Op:=swapOp (!hole i.2) (lower i)

theorem ordinary_car:CAR (lower (J:=Free)):=by
  have h:=Sea.ordinary (J:=Free)
  exact h

theorem electron_car:CAR electron:=ordinary_car.switched (fun i=> !hole i.2)

def densityBasis (k:Site):HilbertBasis (D.index M (M.charged k)) ℂ D.Space:=D.modes M (M.charged k)

def rotateOp (j:D.Mode M):Op:=Sea.changed D.onsite (D.densityBasis M) electron_car j
def occupied (j:D.Mode M):Bool:=D.filled M (M.charged j.1) j.2
def destroy (j:D.Mode M):Op:=swapOp (!D.occupied M j) (D.rotateOp M j)

theorem car:CAR (D.destroy M):=
  (Sea.rotate D.onsite (D.densityBasis M) electron_car).switched (fun j=> !D.occupied M j)

theorem all_states (v:Field) (n:‖v‖=1) (e:∀ j,D.destroy M j v=0):
    ⊤≤(Submodule.span ℂ (range (ket (D.destroy M) v))).topologicalClosure:=by
  apply total v n
  have a:∀ j,inter (cyclic (D.destroy M) v) (D.rotateOp M j):=
    fun j=>inter.recover (d:= !D.occupied M j) ((D.car M).commutes v e j)
  have b:=revert_basis D.onsite (D.densityBasis M) electron_car _ a
  exact fun i=>inter.recover (d:= !hole i.2) (b i)

end Hop
end Tower
end Model
end UV.OpticalMoment
