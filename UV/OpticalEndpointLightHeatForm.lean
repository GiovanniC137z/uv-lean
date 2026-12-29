import UV.OpticalEndpointLightSlope
import UV.OpticalEndpointLightReconstruct

/-! The small-time heat deficit controls the full shifted form norm. This is a form-domain theorem, including for unbounded free generators. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution.Frame
open Transfer
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable {J:V→L[ℂ]Z} (F:Frame J)


theorem attain [CompleteSpace V] (z:Z) {C:ℝ} (p:0≤C)
    (h:∀ t:ℝ,0<t→F.deficit z t≤C^2):
    ∃ x:V,J x=z ∧ ‖x‖≤C:=by
  apply F.recover z p
  intro s
  have d:Tendsto (fun t=>∑ i∈s,F.ratio t i*coeff F.b z i) (𝓝[>] 0)
      (𝓝 (∑ i∈s,F.charge z i)):=
    tendsto_finset_sum _ (fun i _=>(F.ratio_limit i).mul_const _)
  apply le_of_tendsto d
  filter_upwards [self_mem_nhdsWithin] with t (m:0<t)
  refine le_trans ?_ (h t m)
  have k:=F.deficit_sum z t
  rw [←k.tsum_eq]
  exact k.summable.sum_le_tsum _ fun i _=>mul_nonneg (F.ratio_bounds m i).1 (sq_nonneg _)

end Resolution.Frame

end UV.RadialLight
