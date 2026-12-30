import UV.OpticalStateTracePath
import UV.OpticalEndpointInfiniteConclusion

/-! The continuous spatial densities include finite products evaluated on one history. The usual translation deltas have already been removed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open UV.SectorPlane UV.NeutralTipPair

variable (M : Model) {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
  {F : M.History × Y → ℂ} (a : M.SpatialDensity μ F)
  {d e : Preparation} {ρ : State →L[ℂ] State}

include a in
theorem continuum_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v w : State,
      Integrable (M.pairedNormal F v w) (M.geometry.prod μ) ∧
      (∫ z, ‖M.pairedNormal F v w z‖ ∂M.geometry.prod μ) ≤ ‖v‖ * (D * ‖w‖) := by
  obtain ⟨D,h,b⟩ := M.normal_l1 (M.spatial_conditional a)
  refine ⟨D,h,fun v w => ?_⟩
  have t := b v w
  have i : Integrable (M.pairedNormal F v w) (M.geometry.prod μ) :=
    ⟨(M.paired_normal_m (M.spatial_conditional a).1 _ _).aestronglyMeasurable,
      t.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at t
  exact ⟨i,t⟩

def spatialEnds : Ends (M.geometry.prod μ) (M.pairedNormal F) where
  left := M.endAt 0 ∘ Prod.fst
  right := M.endAt M.T ∘ Prod.fst
  left_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  right_q := (at_end M _).comp Measure.quasiMeasurePreserving_fst
  factor := F
  eq v w z := by
    rw [pairedNormal,mul_right_comm]
    rfl
  int v w := by
    obtain ⟨D,_,h⟩ := continuum_bound M a
    exact (h v w).1

include a in
theorem spatial_shared (rd : Represents d.v ρ) (re : Represents e.v ρ) :
    Common (M.geometry.prod μ) (M.pairedNormal F) d e ∧
      (∫ z, d.folded (M.pairedNormal F) z ∂Measure.count.prod (M.geometry.prod μ)) =
      ∫ z, e.folded (M.pairedNormal F) z ∂Measure.count.prod (M.geometry.prod μ) := by
  have m := M.paired_normal_m (M.spatial_conditional a).1
  have b := continuum_bound M a
  have u := d.trace_bound m b
  have v := e.trace_bound m b
  obtain ⟨D,_,h⟩ := b
  have A := spatialEnds M a
  exact ⟨A.common (D := D) (fun x y => (h x y).2) rd re u v,
    A.independent (D := D) (fun x y => (h x y).2) d e rd re u v⟩

end UV.OpticalMoment.StateTrace
