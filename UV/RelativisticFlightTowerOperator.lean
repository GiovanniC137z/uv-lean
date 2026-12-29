import UV.RelativisticFlightTowerContact

/-! Operators and evaluation rows act in the weighted representation of the full internal Hilbert space. -/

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

namespace Ribbon
variable {M} (A:Ribbon M n)

def raw (p:Shot n):Op M D:=operator (law M D) (A.kernel D p)
def out (p:Shot n) (x:Point):D.Film M:=SlabKernel.row (law M D) (A.kernel D p) x

theorem raw_m:Action (A.raw D):=kernel_act (law M D) (D.film M) (A.kernel D)
  (A.entry_m D measurable_fst.fst measurable_fst.snd measurable_snd)
theorem out_m {Z:Type} [MeasurableSpace Z] {p:Z→Shot n} {x:Z→Point}
    (a:Measurable p) (b:Measurable x):StronglyMeasurable (fun z=>A.out D (p z) (x z)):=by
  apply from_coordinates (D.film M)
  intro i
  simp_rw [←inner_conj_symm (x:=D.film M i),out,row_pair]
  have w:=A.entry_m D (a.comp measurable_fst) (b.comp measurable_fst) measurable_snd
  exact Complex.continuous_conj.measurable.comp ((w.mul
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable)

def bare (M:Model) (n:ℕ) (i:Bool):Ribbon M n:=
  ⟨Leg.bare M n i,Mark.blank M n,fun _=>M.bias,measurable_const,i⟩

theorem same (M:Model) (p:Shot n) (i:Bool):
    (bare M n i).raw D p=(D.rates M (M.charged p.2)).fullOp (fluxPick (D.pair (M.charged p.2)) i) D.C.ν i:=by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [operator_coe (law M D) ((bare M n i).kernel D p) f,
    operator_coe (law M D) (D.edge M i (M.charged p.2)) f] with x a b
  refine a.trans (Eq.trans ?_ b.symm)
  congr 1
  funext y
  congr 1
  change (bare M n i).entry D p x y=(D.edge M i (M.charged p.2)).val x y
  simp only [entry,bare,Leg.empty,Mark.blank_eq]
  cases i <;> rfl

end Ribbon

end Visits
end Tower
end Model
end UV.OpticalMoment
