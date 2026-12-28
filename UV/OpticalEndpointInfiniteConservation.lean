import UV.OpticalEndpointInfinitePlan

/-! After grounding one vertex the remaining spatial conservation equations have exactly one solution for each assignment of chord momenta. No constraint on physical temporal frequencies is introduced. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink
variable {E : Type} {m : ℕ} {A : E→Fin m→ℝ} [Fintype E] [DecidableEq E]
    (R : WilsonIncidenceBasis A)

def spatialBalance (A : E→Fin m→ℝ) (b : Fin m→Spatial) (f : E→Spatial) : Prop :=
  ∀ k : Fin 3, (∑ e,(f e k) • A e)=fun j=>b j k

theorem conservation (b : Fin m→Spatial) (z : SpatialChart R) :
    spatialBalance A b (flow R b z) ∧ ∀ i : R.Chord,flow R b z i=z i := by
  constructor
  · intro k
    simpa only [flow,space,ordered_photon_chart_space,inject,pack_succ] using
      R.balance (inject b) (inject z) k.succ
  · intro i
    rw [flow,R.chord_flow,inject,space_pack]

theorem solution (b : Fin m→Spatial) (z : SpatialChart R) {f : E→Spatial}
    (h : spatialBalance A b f) (c : ∀ i : R.Chord,f i=z i) : f=flow R b z := by
  have e : inject f=R.flow (inject b) (inject z) := by
    refine R.unique_flow _ _ _ (fun i=>by rw [inject,c,inject]) ?_
    intro k
    cases k using Fin.cases with
    | zero => simp [inject,time_pack];rfl
    | succ j => simpa only [inject,pack_succ] using h j
  funext i
  rw [flow,←e,inject,space_pack]

end ContinuousLoop

end UV.OpticalMoment
