import UV.HeatBulkAddition
import UV.ExpandedFredholmAnalyticMaxwellFamily

/-! All winding images can be summed before taking the two background differences. The integrable control of the series holds simultaneously in the radial parameter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


variable {I:Type} [Countable I]
theorem Pulse.hasSum {P:I→ℝ} {f:I→Path Ω} {g:Path Ω} (h:∀ i,Pulse μ c (P i) (f i))
    (a:HasSum P p) (b:∀ x t s,HasSum (fun i=>f i x t s) (g x t s)):Pulse μ c p g:=by
  choose r r₀ m v d w using fun i=>(h i).2
  have u:=a.summable.of_nonneg_of_le (fun i=>integral_nonneg (r₀ i)) d
  obtain ⟨i,z⟩:=ExpandedFredholm.nonnegative_series_integrable_and_ae_summable μ r r₀ m v u
  have y:Summable (fun j=>∫ x,‖r j x‖ ∂μ):=by
    simp_rw [Real.norm_of_nonneg (r₀ _ _)]
    exact u
  refine ⟨ge_of_tendsto' a (fun _=>Finset.sum_nonneg fun j _=>(h j).1),fun x=>∑' j,r j x,
    fun _=>tsum_nonneg fun _=>r₀ _ _,?_,i,?_,?_⟩
  · have q:=Measurable.ennreal_tsum (fun j=>(m j).ennreal_ofReal)
    simpa only [ENNReal.tsum_toReal_eq (fun _=>ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (r₀ _ _)] using q.ennreal_toReal
  · rw [←integral_tsum_of_summable_integral_norm v y,←a.tsum_eq]
    exact u.tsum_le_tsum d a.summable
  filter_upwards [ae_all_iff.mpr w,z] with x k e
  intro t
  have l:HasSum (fun j=>c*r j x) (c*∑' j,r j x):=e.hasSum.mul_left _
  exact Bound.limit (Bound.sum (fun i=>k i t)) a l (b x t)

end Fluctuation
end UV.HeatBulk
