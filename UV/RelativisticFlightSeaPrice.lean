import UV.RelativisticFlightSeaMatrix
import UV.RelativisticFlightSeaCash
import UV.RelativisticFlightSeaHS

/-! Pointwise operator and endpoint bounds whose prices are square-summable over the retained charged site. The intermediate edges may use the uniform estimate and the two cut edges use the full square sums. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
open UV.FixedShell
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} [SFinite μ] [SFinite ν]
  {P Q R:M.Ticket n}

structure SceneEdge (d:ℕ) (P:M.Ticket n) (L:M.Shot n→M.scene d):Prop where
  m:Action L
  hs:∀ u h,∃ f:Site→ℝ≥0∞,summed f (M.invoice P u h) ∧
    ∀ k,HS (M.filmBasis d) (L (u,k)) (f k)

structure SceneTip (d:ℕ) (P:M.Ticket n) (x:M.Shot n→M.film d):Prop where
  m:StronglyMeasurable x
  mass:∀ u h,summed (fun k=>‖x (u,k)‖ₑ) (M.invoice P u h)

def route (y:M.Trial n→Site) (p:M.Shot n):M.Shot n:=(p.1,p.2+y p.1)
theorem route_m {y:M.Trial n→Site} (m:Measurable y):Measurable (M.route y):=
  measurable_fst.prodMk (measurable_snd.add (m.comp measurable_fst))

variable {L:M.Shot n→M.scene d} {y:M.Trial n→Site} {x:M.Shot n→M.film d}
theorem edge_shift (a:M.SceneEdge d P L) (m:Measurable y):
    M.SceneEdge d P (fun p=>L (M.route y p)):=by
  refine ⟨a.m.compose (M.route_m m),fun u h=>?_⟩
  obtain ⟨f,b,c⟩:=a.hs u h
  refine ⟨fun k=>f (k+y u),?_,fun k=>c _⟩
  exact ((Equiv.addRight (y u)).tsum_eq (fun k=>f k^2)).le.trans b

theorem tip_shift (a:M.SceneTip d P x) (m:Measurable y):
    M.SceneTip d P (fun p=>x (M.route y p)):=by
  refine ⟨a.m.comp_measurable (M.route_m m),fun u h=>?_⟩
  exact ((Equiv.addRight (y u)).tsum_eq (fun k=>‖x (u,k)‖ₑ^2)).le.trans (a.mass u h)

theorem ribbon_edge (A:M.Ribbon n d):M.SceneEdge d A.totalFee A.raw:=
  ⟨A.raw_m,fun u h=>⟨_,A.cost_summed u h,fun _=>A.raw_hs _⟩⟩

end Model

end UV.OpticalMoment
