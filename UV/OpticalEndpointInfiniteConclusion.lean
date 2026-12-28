import UV.OpticalEndpointInfiniteExternal

/-! Continuous spatial densities at finite joint order. Every connected factor has its own grounded spatial chart and complete photon pairing. A product always uses just one surviving history and one pair of normal endpoint states. -/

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


open ContinuousLoop

inductive SpatialDensity :
    {Y : Type}→ [MeasurableSpace Y]→(μ : Measure Y)→ [SFinite μ]→(M.History × Y→ℂ)→Prop where
  | component {n m : ℕ} {G : CTPacketGraph (Fin n) m} (e : External G) (a : Fin n→Bool)
      {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y] (ρ : Measure A) [IsFiniteMeasure ρ]
      {ν : Measure Y} [SFinite ν] {l r : List (Fin n)} {F}
      (d : (e.plan.route M a A).Graph l r ν F) (u : exactList l) (v : exactList r) :
      SpatialDensity (e.plan.law ρ ν) (e.plan.graph M a F)
  | constant (c : ℂ) : SpatialDensity (Measure.dirac ()) (fun _=>c)
  | sum {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {F G}
      (f : SpatialDensity μ F) (g : SpatialDensity μ G) :
      SpatialDensity μ (fun q=>F q+G q)
  | product {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν] {F G}
      (f : SpatialDensity μ F) (g : SpatialDensity ν G) :
      SpatialDensity (μ.prod ν) (fun q=>F (q.1,q.2.1)*G (q.1,q.2.2))

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {F : M.History × Y→ℂ}

theorem spatial_conditional (d : M.SpatialDensity μ F) : M.controlled μ F := by
  induction d with
  | component e a ρ d u v =>
    exact e.plan.conditional M a ρ ((e.plan.route M a _).graph_rule d) u v
  | constant c => exact M.fixed_density _ measurable_const (norm_nonneg c) (fun _ _=>le_rfl)
  | sum _ _ i j => exact M.density_sum i j
  | product _ _ i j => exact M.density_pair i j

theorem omega_continuum (d : M.SpatialDensity μ F) :
    ∃ C : ℝ,0≤C ∧ ∀ v w : NormalVector,
      let J := M.pairedNormal F (toStationary v) (toStationary w)
      Integrable J (M.geometry.prod μ) ∧
        (∫ q,‖J q‖ ∂M.geometry.prod μ)≤‖v‖*(C*‖w‖) :=
  M.continuous_normal_graph (M.spatial_conditional d)

end Model

end UV.OpticalMoment
