import UV.RelativisticFlightTowerOperator
import UV.RelativisticFlightTowerVacuum

/-! A translation-uniform bound on the dressed blocks. Either off-diagonal block contributes an actual unmarked ribbon to its trace. -/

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

def cap:=1+√(M.slab.real univ*D.budget M)
def maximum:=1+cap M D*(1+D.budget M/M.m)*cap M D
theorem max_nn:0≤maximum M D:=by
  have h:=D.budget_nn M
  have m:=M.hm
  unfold maximum cap
  positivity

def fixedFee:Fee n:=Fee.scalar (maximum M D) (max_nn ..)
def block (i j:Bool) (k:Site):Op M D:=
  (D.rates M (M.charged k)).invBlock (D.pair (M.charged k)) D.C.ν (D.film M) i j
theorem block_cost (i j:Bool) (k:Site):‖block M D i j k‖≤maximum M D:=by
  refine ((D.rates M (M.charged k)).block_bound (D.pair (M.charged k)) D.C.ν (D.film M) i j).trans ?_
  have c:=D.small M (M.charged k)
  have b:=M.chargeCost_nn (D.pair (M.charged k)) D.C.ν
  have g:=M.hm
  have p:=b.trans c
  unfold blockRate capRate costRate maximum cap
  gcongr

theorem single_contact (p:Shot n) (U V:Op M D):
    let W:=block M D false false p.2
    let X:=(Ribbon.bare M n false).raw D p
    let Y:=(Ribbon.bare M n true).raw D p
    block M D false true p.2*V= -(W*X*V) ∧
    block M D true false p.2*U= -(Y*(W*U)):=by
  simp only [Ribbon.same,block,Rates.invBlock,neg_mul,mul_assoc]
  exact ⟨rfl,rfl⟩

end Visits
end Tower
end Model
end UV.OpticalMoment
