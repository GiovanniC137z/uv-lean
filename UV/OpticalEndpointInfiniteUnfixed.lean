import UV.OpticalEndpointInfiniteFixed

/-! Joint Lebesgue estimate in independent external transfers and chord variables. This step permits packets crossing exceptional transfers. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}
variable (G : CTPacketGraph E n) [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

open MeasureTheory.Measure

abbrev Out := ↥G.marked→Spatial
abbrev Reduced := Out G × SpatialChart R
abbrev Extra := (↥G.marked→ℝ) × Dummy R

def fromMarked {Y : Type} [Zero Y] (b : ↥G.marked→Y) (i : Fin n) :=
  if h : i∈G.marked then b ⟨i,h⟩ else 0

def openFlow (x : Reduced G R) := flow R (fromMarked G x.1) x.2

def repartition : (Extra G R × Reduced G R) ≃ₗ[ℝ] G.Free R :=
  (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans ((box ↥G.marked).prodCongr (box R.Chord))

local instance reducedHaar : IsAddHaarMeasure (volume : Measure (Reduced G R)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Out G)) (volume : Measure (SpatialChart R))

local instance extraHaar : IsAddHaarMeasure (volume : Measure (Extra G R)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (↥G.marked→ℝ)) (volume : Measure (Dummy R))

omit [Fintype E] [DecidableEq E] in
theorem inject_out (t : ↥G.marked→ℝ) (x : Out G) :
    (fun j=>G.injection (box _ (t,x)) j 0)=fromMarked G t ∧
      space ∘ G.injection (box _ (t,x))=fromMarked G x := by
  constructor <;> funext i <;> by_cases h:i∈G.marked
  · simp only [injection,fromMarked,dif_pos h];exact time_pack _ _
  · simp [injection,fromMarked,h]
  · simp only [Function.comp_apply,injection,fromMarked,dif_pos h];exact space_pack _ _
  · simp [injection,fromMarked,h,space_zero]

def freeRouted (h : ℝ) (x : Reduced G R) := routed G R h (fromMarked G x.1) x.2

theorem free_integrable {h : ℝ} (hh : 0<h) : Integrable (freeRouted G R h) := by
  haveI : IsAddHaarMeasure (volume : Measure (G.Free R)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure G.Transfers) (volume : Measure (Chart R))
  haveI : IsAddHaarMeasure (volume : Measure (Extra G R × Reduced G R)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Extra G R)) (volume : Measure (Reduced G R))
  have u:=pull (repartition G R) (volume : Measure (Extra G R × Reduced G R))
    (G.free R (through_input E hh)).2
  obtain ⟨t,q⟩:=u.prod_right_ae.exists
  apply peel (dummy_pos G R (fromMarked G t.1) t.2)
  apply q.congr
  filter_upwards with z
  change G.weight R (through h) (G.injection (box _ (t.1,z.1))) (box _ (t.2,z.2))=_
  rw [split_weight,(split_box t.2 z.2).1,(split_box t.2 z.2).2,(inject_out G t.1 z.1).1,
    (inject_out G t.1 z.1).2]
  rfl

end ContinuousLoop

end UV.OpticalMoment
