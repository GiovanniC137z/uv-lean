import UV.OpticalEndpointRotorJointBound
import UV.OpticalEndpointRotorCell
import UV.OpticalEndpointBulkJoint

/-! The Haar variable is sampled exactly once per vacuum or response graph, with all uncut and contracted lines carried by the same jointly integrated expression. -/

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

open UV.FixedShell Rotor

structure RotorGraph where
  n : ℕ
  X : Type
  [ma : MeasurableSpace X]
  μ : Measure X
  [fa : IsFiniteMeasure μ]
  Y : Type
  [mc : MeasurableSpace Y]
  ν : Measure Y
  [fc : SFinite ν]
  F : M.Base (Aug (Cell × X)) n × Y→ℂ
  left : List (Fin n)
  right : List (Fin n)
  graph : M.Graph (Aug (Cell × X)) n left right ν F
  pairL : exactList left
  pairR : exactList right

attribute [instance] RotorGraph.ma RotorGraph.mc RotorGraph.fa RotorGraph.fc

namespace RotorGraph
variable {M} (q : M.RotorGraph) (L : ℝ) (l : ℤ) (N : ℕ) (d : Preparation)

abbrev sample := M.PolarInput (Cell × q.X) q.Y q.n
abbrev measure := M.selected (fun _ : Fin q.n=>false) (cube.prod q.μ) q.ν
def density (v w : State) := M.twisted l N (fun x : Cell × q.X=>Rotor.bias L x.1) q.F v w

theorem density_m (v w : State) : Measurable (q.density L l N v w) :=
  M.twisted_m l N _ ((bias_m L).comp measurable_fst) (M.graph_rule q.graph).1 v w

theorem bound :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      Integrable (q.density L l N v w) q.measure ∧
      (∫ z,‖q.density L l N v w z‖ ∂q.measure)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,u,g⟩:=M.rotor_graph l N (fun x : Cell × q.X=>Rotor.bias L x.1)
    ((bias_m L).comp measurable_fst) q.graph q.pairL q.pairR (cube.prod q.μ)
  refine ⟨D,u,fun v w=>?_⟩
  have h:=M.chosen_le (fun _ : Fin q.n=>false) (cube.prod q.μ) q.ν
  have x:=g v w
  exact ⟨x.1.mono_measure h,(integral_mono_measure h
    (ae_of_all _ fun _=>norm_nonneg _) x.1.norm).trans x.2⟩

def prepared : Term where
  base:=ℕ × q.sample
  μ:=Measure.count.prod q.measure
  val:=d.folded (q.density L l N)

theorem trace_integrable : (q.prepared L l N d).good :=
  d.trace_bound (q.density_m L l N) (q.bound L l N)

end RotorGraph

abbrev RotorOrders := ℕ→List M.RotorGraph
def rotorCoefficients (L : ℝ) (l : ℤ) (N : ℕ) (d : Preparation)
    (A : M.RotorOrders) (n : ℕ) : Coeff :=
  (A n).map fun q=>q.prepared L l N d

theorem rotor_good (L : ℝ) (l : ℤ) (N : ℕ) (d : Preparation)
    (A : M.RotorOrders) (n : ℕ) : Coeff.Good (M.rotorCoefficients L l N d A n) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact q.trace_integrable L l N d

end Model

end UV.OpticalMoment
