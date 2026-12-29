import UV.PhotonLimitCompareConverge
import UV.PhotonLimitCompareExp

/-! Gaussian comparison for the complete vacuum determinant. It suffices to compare the free laws on test currents closed under the addition of one polygon. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (D:Params) (U:ℕ→Sheet X) (V:Sheet Y)

variable {μ ν U V} {J:(ℕ→Sheet X)→Sheet Y→Prop}
theorem Stable.weight (s:Stable μ ν J) (h:J U V):
    Tendsto (fun n=>∫ x,D.weight (U n) x ∂μ) atTop (𝓝 (∫ x,D.weight V x ∂ν)):=by
  rw [D.weighted ν V]
  simp_rw [Params.series]
  apply limit_expect μ _ _ D.rate_sum (fun n=>D.term_m (U n)) (fun n=>D.term_b (U n))
  intro r
  simp only [Params.term,integral_div]
  exact (s.moment D h r).div_const _

end Comparison
end UV.PhotonLimit
