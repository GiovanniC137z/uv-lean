import UV.PhotonLimitSecondLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Closed subspaces admit Bochner integrals of continuous sections. The ambient Banach space need not be separable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


theorem closed_read {E X:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ:Measure X}
    (V:Submodule ℝ E) (a:IsClosed (V:Set E)) {f:X→E} (c:Continuous f) (h:Integrable f μ)
    (b:∀ x,f x∈V):(∫ x,f x ∂μ)∈V:=by
  haveI :CompleteSpace V:=a.completeSpace_coe
  let g:X→V:=fun x=>⟨f x,b x⟩
  have u:Continuous g:=c.subtype_mk b
  have t:Integrable g μ:=h.norm.mono' u.aestronglyMeasurable (ae_of_all _ fun _=>le_rfl)
  have e:=V.subtypeL.integral_comp_comm t
  rw [show (∫ x,f x ∂μ)=V.subtypeL (∫ x,g x ∂μ) from e]
  exact (∫ x,g x ∂μ).property


end Cell
end UV.PhotonLimit
