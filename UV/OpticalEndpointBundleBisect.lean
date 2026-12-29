import UV.OpticalEndpointBundleCutProduct
import UV.OpticalEndpointCircleHalfCost
import UV.OpticalEndpointBundleBlocks

/-! The two inward half-slabs push forward to the original slab, with the midpoint counted only on a null set. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]

def foldTime (r:Bool) (t:ℝ) := if r then M.T-t else t
def foldPoint (r:Bool) : ℝ × X→ℝ × X:=Prod.map (M.foldTime r) id

theorem foldTime_m (r:Bool) : Measurable (M.foldTime r) := by
  cases r
  · exact measurable_id
  · exact measurable_const.sub measurable_id

theorem foldPoint_m (r:Bool) : Measurable (M.foldPoint (X:=X) r) :=
  (M.foldTime_m r).prodMap measurable_id

theorem halves_measure :
    M.half.slab.map (M.foldTime false)+M.half.slab.map (M.foldTime true)=M.slab := by
  have e:(fun s:ℝ=>M.T-s) ⁻¹' (Ico M.half.T M.T)=Ioc 0 M.half.T:=by
    ext t
    simp only [mem_preimage,mem_Ico,mem_Ioc,half]
    constructor <;> intro h <;> constructor <;> linarith
  have m:=((volume:Measure ℝ).measurePreserving_sub_left M.T).restrict_preimage
    (measurableSet_Ico (a:=M.half.T) (b:=M.T))
  rw [e,Measure.restrict_congr_set Ico_ae_eq_Ioc] at m
  change M.half.slab.map id + M.half.slab.map (fun s=>M.T-s)=_
  rw [Measure.map_id,m.map_eq]
  have u:Ioc 0 M.half.T ∪ Ioc M.half.T M.T=Ioc 0 M.T:=
    Ioc_union_Ioc_eq_Ioc M.middle.1 M.middle.2
  rw [slab,←Measure.restrict_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc,u]

theorem block_measure :
    (M.half.spaceTime μ).map (M.foldPoint false)+(M.half.spaceTime μ).map (M.foldPoint true)=
    M.spaceTime μ := by
  have t (r:Bool):(M.half.spaceTime μ).map (M.foldPoint r)=
      (M.half.slab.map (M.foldTime r)).prod μ:=by
    rw [foldPoint,spaceTime,←Measure.map_prod_map _ _ (M.foldTime_m r) measurable_id,Measure.map_id]
  rw [t,t,←Measure.add_prod,M.halves_measure]

theorem block_portion (r:Bool) :
    (M.half.spaceTime μ).map (M.foldPoint r)≤M.spaceTime μ := by
  rw [←M.block_measure μ]
  intro s
  rw [Measure.add_apply]
  cases r
  · exact le_add_right le_rfl
  · exact le_add_left le_rfl

theorem block_ae (r:Bool) {p:ℝ × X→Prop} (h:∀ᵐ x ∂M.spaceTime μ,p x) :
    ∀ᵐ x ∂M.half.spaceTime μ,p (M.foldPoint r x) :=
  ae_of_ae_map (M.foldPoint_m r).aemeasurable ((ae_mono (M.block_portion μ r)) h)

omit [IsFiniteMeasure μ] in
theorem block_interior : ∀ᵐ x ∂M.half.spaceTime μ,x.1 ∈ Ioo 0 M.half.T := by
  have h:∀ᵐ t ∂M.half.slab,t ∈ Ioo 0 M.half.T:=by
    rw [slab,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  exact Measure.quasiMeasurePreserving_fst.ae h

end Model

end UV.OpticalMoment
