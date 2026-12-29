import UV.OpticalEndpointGapDirect
import UV.OpticalEndpointCoefficient

/-! Incidence-generated graphs in the exact scalar and derivative-spinor action, with closure frequencies and independent Maxwell momenta in the product law. -/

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
variable (M : Model false)
open Gap

open UV.FixedShell (Term Coeff)
local instance path_prob : IsProbabilityMeasure M.law := neutral_continuous_radial_probability M.ht

structure Unscaled {cal:Bool} (M:Model cal) where
  n : ℕ
  aux : Type
  [ma : MeasurableSpace aux]
  fractions : Measure aux
  [fa : IsFiniteMeasure fractions]
  carrier : Type
  [mc : MeasurableSpace carrier]
  ν : Measure carrier
  [fc : SFinite ν]
  F : M.Base aux n × carrier→ℂ
  l : List (Fin n)
  r : List (Fin n)
  incidence : M.Graph aux n l r ν F
  pairL : exactList l
  pairR : exactList r

attribute [instance] Unscaled.ma Unscaled.mc Unscaled.fa Unscaled.fc

def sectorGraph (q:M.Unscaled) (N:ℕ) (φ:M.Phase q.aux) (j:Gap.Sector) (v w:RadialL2) :=
  M.integrand (M.weight N φ v w j.val) q.F

theorem uniform_graph (q:M.Unscaled) (N:ℕ) :
    ∃ D:ℝ,0≤D ∧ ∀ φ:M.Phase q.aux,∀ j:Gap.Sector,∀ v w:RadialL2,
      Integrable (M.sectorGraph q N φ j v w) (M.ensemble q.n q.fractions q.ν) ∧
      (∫ z,‖M.sectorGraph q N φ j v w z‖ ∂M.ensemble q.n q.fractions q.ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,d,h⟩:=M.joint_nonzero (M.graph_rule q.incidence) q.pairL q.pairR q.fractions N
  exact ⟨D,d,fun φ j v w=>h φ v w j.val j.property⟩

theorem sector_fibres (q:M.Unscaled) (N:ℕ) (φ:M.Phase q.aux) :
    BoundedFibres (M.sectorGraph q N φ) (M.ensemble q.n q.fractions q.ν) := by
  obtain ⟨D,d,h⟩:=M.uniform_graph q N
  exact ⟨fun j v w=>M.integrand_m (M.weight_m N φ v w j.val) (M.graph_rule q.incidence).1,D,d,h φ⟩

theorem sector_sum (q:M.Unscaled) (N:ℕ) (φ:M.Phase q.aux) :
    ∃ D:ℝ,0≤D ∧ ∀ v w:Gap.Vector,
      Integrable (Gap.diagonal (M.sectorGraph q N φ) v w)
        (Measure.count.prod (M.ensemble q.n q.fractions q.ν)) ∧
      (∫ z,‖Gap.diagonal (M.sectorGraph q N φ) v w z‖
        ∂Measure.count.prod (M.ensemble q.n q.fractions q.ν))≤‖v‖*(D*‖w‖) :=
  direct_bound (M.sector_fibres q N φ)

def sectorTerm (d:Gap.Trace) (N:ℕ) (q:M.Unscaled) (φ:M.Phase q.aux) : Term where
  base:=ℕ × Gap.Sector × M.Input q.aux q.carrier q.n
  μ:=Measure.count.prod (Measure.count.prod (M.ensemble q.n q.fractions q.ν))
  val:=Gap.prepared (M.sectorGraph q N φ) d

theorem sector_trace (d:Gap.Trace) (N:ℕ) (q:M.Unscaled) (φ:M.Phase q.aux) :
    (M.sectorTerm d N q φ).good :=
  Gap.trace_bound (M.sector_fibres q N φ) d

end Model

end UV.OpticalMoment
