import UV.OpticalEndpointLightGram

/-! Trace class of the positive operator by its diagonal on arbitrary orthonormal families. Finite sums already have the claimed uniform bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

namespace Coil
variable (C:Coil X P) [CompleteSpace X]
theorem nonnegative (x:X):0 ≤ inner ℝ (C.relative x) x:=by
  rw [C.quadratic]
  exact integral_nonneg fun _=>sq_nonneg _

theorem trace_bound {J:Type} {b:J→X} (h:Orthonormal ℝ b) (s:Finset J):
    ∑ i∈s,inner ℝ (C.relative (b i)) (b i)≤C.cost:=by
  simp_rw [C.quadratic]
  rw [←integral_finset_sum _ (fun i _=>C.int (b i))]
  apply integral_mono (integrable_finset_sum _ (fun i _=>C.int (b i))) C.diagonal
  intro w
  change ∑ i∈s,‖inner ℝ (C.K w) (b i)‖^2≤_
  simp_rw [norm_inner_symm (C.K w)]
  exact h.sum_inner_products_le _

theorem trace_class {J:Type} {b:J→X} (h:Orthonormal ℝ b):
    let f:=fun i=>inner ℝ (C.relative (b i)) (b i)
    Summable f ∧ ∑' i,f i≤C.cost:=by
  intro f
  have m:=summable_of_sum_le (f:=f) (fun _=>C.nonnegative _) (C.trace_bound h)
  exact ⟨m,le_of_tendsto m.hasSum (.of_forall (C.trace_bound h))⟩
end Coil


end UV.RadialLight
