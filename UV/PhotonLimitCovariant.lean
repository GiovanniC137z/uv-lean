import UV.PhotonLimitPull
import UV.PhotonLimitSampleLaw

/-! The transformed measurements are evaluations of the very same random tempered distribution on the transformed tests. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


theorem potential_sum (f:Tests) (τ:View):
    G.potential f τ=∑ i,∫ x,restore (f i) x • G.component i (τ x):=by
  change (limit G.law) (∑ i,G.channel f τ i)=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  exact G.beam_target (restore (f i)) (axis i).val τ

theorem moved_potential (f:Tests) (h:Event):
    G.potential (translate h f) plain=G.potential f (move h):=by
  rw [potential_sum,potential_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←integral_add_left_eq_self _ h]
  simp only [translate,(shift_preserves h).commute,Tempered.shift_read]
  rfl

theorem change_sign:MeasurePreserving turn volume volume:=
  (Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id (volume:Measure Spatial))
theorem sign_embed:MeasurableEmbedding turn:=
  (MeasurableEquiv.neg ℝ).measurableEmbedding.prodMap (MeasurableEquiv.refl Spatial).measurableEmbedding

theorem reflected_potential (f:Tests):
    G.potential (reverseTime f) plain=G.potential f turn:=by
  rw [potential_sum,potential_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←change_sign.integral_comp sign_embed]
  simp only [reverseTime,reflection_preserves.commute,reflect_read]
  rfl

theorem invariant (f:Tests) (h:Event):
    G.law.weyl (G.potential (translate h f) plain)=G.law.weyl (G.potential f plain):=by
  rw [moved_potential,stationary]
theorem reflection {I:Type} [Fintype I] (f:I→Tests) (p:∀ i,Future (f i)):
    Good (fun i j=>G.law.weyl (G.magnetic (reverseTime (f i)) plain-G.magnetic (f j) plain)):=by
  simp only [magnetic,reflect_curl,reflected_potential]
  exact G.magnetic_positive f p

end Family
end Cell
end UV.PhotonLimit
