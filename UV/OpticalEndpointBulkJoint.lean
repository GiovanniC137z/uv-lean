import UV.OpticalEndpointBulkDomain
import UV.OpticalEndpointCircleSample

/-! The full polar history, fractions, all charged slots and closure frequencies, with a separate boundary or bulk rule at each photon index. -/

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
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ} (b : Fin n→Bool) (μ : Measure X) (ν : Measure Y)
  [IsFiniteMeasure μ] [SFinite ν]

abbrev selected := M.geometry.prod (μ.prod ((modesLaw b).prod ν))

theorem select_polar :
    M.selected b μ ν = (M.polarLaw n μ ν).restrict
      (univ ×ˢ univ ×ˢ modeChoice b ×ˢ univ) := by
  rw [selected,select_modes,Measure.restrict_prod_eq_prod_univ,
    right_restrict,right_restrict]

theorem chosen_le : M.selected b μ ν ≤ M.polarLaw n μ ν := by
  rw [M.select_polar]
  exact Measure.restrict_le_self

namespace Shifting
variable {M} (q : M.Shifting) (a : Fin q.n→Bool) (l : ℤ) (N : ℕ) (d : Preparation)

theorem physical_order :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State,
      Integrable (M.insertion l N q.F v w) (M.selected a q.fractions q.ν) ∧
      (∫ z,‖M.insertion l N q.F v w z‖ ∂M.selected a q.fractions q.ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,u,g⟩:=q.uniform l N
  refine ⟨D,u,fun v w=>?_⟩
  have h:=M.chosen_le a q.fractions q.ν
  have x:=g v w
  exact ⟨x.1.mono_measure h,(integral_mono_measure h
    (ae_of_all _ fun _=>norm_nonneg _) x.1.norm).trans x.2⟩

def actual : Term where
  base:=ℕ × M.PolarInput q.aux q.carrier q.n
  μ:=Measure.count.prod (M.selected a q.fractions q.ν)
  val:=d.folded (M.insertion l N q.F)

theorem actual_absolute : (q.actual a l N d).good :=
  d.trace_bound (M.insertion_m l N (M.graph_rule q.incidence).1) (q.physical_order a l N)
end Shifting

end Model

end UV.OpticalMoment
