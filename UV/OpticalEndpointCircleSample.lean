import UV.OpticalEndpointCirclePreparation

/-! An angular contraction consists of graph incidence data and finite auxiliary integrations. No convergence assumption is placed on the contraction. -/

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

open UV.FixedShell

instance finitePolar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SFinite ν] :
    SFinite (M.polarLaw n μ ν) := by
  letI : SigmaFinite (tuples beamLaw n) := inferInstance
  letI : SFinite (carriers n ν) := inferInstance
  exact inferInstance

structure Shifting where
  n : ℕ
  aux : Type
  [ma : MeasurableSpace aux]
  fractions : Measure aux
  [fa : IsFiniteMeasure fractions]
  carrier : Type
  [mc : MeasurableSpace carrier]
  ν : Measure carrier
  [fc : SFinite ν]
  F : M.Base (Aug aux) n × carrier→ℂ
  l : List (Fin n)
  r : List (Fin n)
  incidence : M.Graph (Aug aux) n l r ν F
  pairL : exactList l
  pairR : exactList r

attribute [instance] Shifting.ma Shifting.mc Shifting.fa Shifting.fc

namespace Shifting
variable {M} (q : M.Shifting) (l : ℤ) (N : ℕ) (d : Preparation)

theorem uniform :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      Integrable (M.insertion l N q.F v w) (M.polarLaw q.n q.fractions q.ν) ∧
      (∫ z,‖M.insertion l N q.F v w z‖ ∂M.polarLaw q.n q.fractions q.ν)≤‖v‖*(D*‖w‖) :=
  M.angular_graph l N q.incidence q.pairL q.pairR q.fractions

def term : Term where
  base:=ℕ × M.PolarInput q.aux q.carrier q.n
  μ:=Measure.count.prod (M.polarLaw q.n q.fractions q.ν)
  val:=d.folded (M.insertion l N q.F)

theorem absolute : (q.term l N d).good :=
  d.trace_bound (M.insertion_m l N (M.graph_rule q.incidence).1) (q.uniform l N)

end Shifting

abbrev GraphOrders := ℕ→List M.Shifting

def preparedGraphs (l : ℤ) (N : ℕ) (d : Preparation) (A : M.GraphOrders) (n : ℕ) : Coeff :=
  (A n).map (fun q=>q.term l N d)
theorem prepared_good (l : ℤ) (N : ℕ) (d : Preparation) (A : M.GraphOrders) (n : ℕ) :
    Coeff.Good (M.preparedGraphs l N d A n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact q.absolute l N d

end Model

end UV.OpticalMoment
