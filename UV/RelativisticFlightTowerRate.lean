import UV.RelativisticFlightTowerAverage
import UV.RelativisticFlightTowerContinuity
import UV.RelativisticFlightTowerPositive
import UV.RelativisticFlightTowerInverse
import UV.RelativisticFlightTowerDefect

/-! The masses enter inside the square root. No continuity or bounded-operator hypothesis on the unbounded normal generator is used. -/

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
open UV.FixedShell
open UV.Flight
variable {b:ℕ}
namespace Hop
variable (D:Hop)
variable (M:Model)

def mass (i:State):=M.m+D.C.level i.1
theorem mass_ge (i:State):M.m≤D.mass M i:=le_add_of_nonneg_right (D.C.nn _)
theorem mass_pos (i:State):0<D.mass M i:=M.hm.trans_le (D.mass_ge M _)

def rates (x:S):Rates M State where
  speed i:=Flight.energy (D.mass M i) ‖x‖
  lo i:=(D.mass_ge M i).trans (energy_ge ..)

abbrev Film:=Lp ℂ 2 (M.spaceTime D.C.ν)
abbrev Idx:=(has_complex_basis (M.spaceTime D.C.ν)).choose
instance count:Countable (D.Idx M):=(has_complex_basis (M.spaceTime D.C.ν)).choose_spec.1
def film:HilbertBasis (D.Idx M) ℂ (D.Film M):=
  Classical.choice (has_complex_basis (M.spaceTime D.C.ν)).choose_spec.2

def edge (p:Bool) (x:S):=(D.rates M x).fullEdge (fluxPick (D.pair x) p) p
abbrev terms (x:S):=(D.rates M x).offTerms (D.pair x) D.C.ν (D.film M)
instance count_terms (x:S):Countable (D.terms M x).I:=D.count M
def Z (x:S):=(D.rates M x).partition (D.pair x) D.C.ν (D.film M)

theorem zpos (x:S):0<D.Z M x:=(D.rates M x).strict _ _ _ (D.constant _)
theorem zreal (x:S):(D.terms M x).det=(D.Z M x:ℂ):=(D.rates M x).real_det _ _ _ (D.constant _)

theorem edge_cost (p:Bool) (x:S) (i j:ℝ × State):
    ‖(D.edge M p x).val i j‖≤D.price 0*Grid.shell 4 x:=by
  refine ((D.edge M p x).bounded i j).trans ?_
  cases p <;> exact le_rfl

theorem edge_regular (p:Bool):Regular (D.edge M p):=by
  refine ⟨fun i j=>?_,D.price 0,fun x i j=>(D.edge_cost M p x i j).trans
    (mul_le_of_le_one_right (D.price_nn 0) (shell_le x))⟩
  have h:Continuous (fun x:S=>((D.rates M x).band i.2).directSlot p i.1 j.1):=by
    simp only [directSlot,bareSlot_explicit,timeSlots,Rates.band,rates,Flight.energy]
    split_ifs <;> fun_prop
  change Continuous (fun x=>((D.rates M x).band i.2).directSlot p i.1 j.1*
    (fluxPick (D.pair x) p).hop j.1 i.2 j.2)
  apply h.mul
  cases p
  · exact D.link_c i.2 j.2
  exact Complex.continuous_conj.comp (D.link_c j.2 i.2)

theorem zcontinuous:Continuous (D.Z M):=Complex.continuous_re.comp
  (relative_continuous _ (D.film M) (D.edge_regular M true) (D.edge_regular M false))

end Hop
end Tower
end Model
end UV.OpticalMoment
