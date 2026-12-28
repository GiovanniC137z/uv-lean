import UV.OpticalEndpointShiftNorm

/-! Disjoint union of the genuine integration spaces for the different numbers of cycles. This keeps all the continuous frequencies, including the empty product. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
open UV.MovingChargedDepth
namespace Series
variable {Y:ℕ→Type} [∀ i,MeasurableSpace (Y i)] {X:Type} [MeasurableSpace X]

theorem attach_m (i:ℕ) : Measurable (Sigma.mk i : Y i → Σ j,Y j) :=
  measurable_iff_le_map.mpr (iInf_le (fun j=>(inferInstance:MeasurableSpace (Y j)).map (Sigma.mk j)) i)
theorem stage_m {Z:Type} [MeasurableSpace Z] {f:(Σ j,Y j)→Z}
    (m:∀ i,Measurable (fun y=>f (Sigma.mk i y))) : Measurable f := by
  intro s h
  exact MeasurableSpace.measurableSet_iInf.mpr fun i=>m i h

def aggregate (μ:Measure X) (ν:∀ i,Measure (Y i)) : Measure (Σ i,X × Y i) :=
  Measure.sum fun i=>(μ.prod (ν i)).map (Sigma.mk i)

theorem aggregate_sf (μ:Measure X) (ν:∀ i,Measure (Y i)) [SFinite μ] [∀ i,SFinite (ν i)] :
    SFinite (aggregate μ ν) := by
  unfold aggregate
  infer_instance

theorem aggregate_abs (μ:Measure X) (ν:∀ i,Measure (Y i)) [∀ i,SFinite (ν i)]
    {f:(Σ i,X × Y i)→ℂ} (m:Measurable f) :
    (∫⁻ q,‖f q‖ₑ ∂aggregate μ ν) =
      ∫⁻ x,∑' i,∫⁻ y,‖f ⟨i,x,y⟩‖ₑ ∂ν i ∂μ := by
  have a (i:ℕ) : Measurable (fun q:X × Y i=>‖f ⟨i,q⟩‖ₑ):=
    m.enorm.comp (attach_m (Y:=fun j=>X × Y j) i)
  rw [aggregate,lintegral_sum_measure,
    lintegral_tsum (fun i=>(a i).lintegral_prod_right'.aemeasurable)]
  exact tsum_congr fun i=>(lintegral_map m.enorm (attach_m (Y:=fun j=>X × Y j) i)).trans
    (lintegral_prod _ (a i).aemeasurable)
end Series

end Product

end UV.OpticalMoment
