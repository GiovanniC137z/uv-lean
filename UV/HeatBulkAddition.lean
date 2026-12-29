import UV.HeatBulkPulse

/-! Summation on an arbitrary finite set and closure under pointwise limits. Neither operation changes the constants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


theorem Bound.zero:Bound 0 0 (fun _=>0):=by
  constructor <;>simp

theorem Pulse.zero:Pulse μ c 0 (fun _ _ _=>0):=by
  refine ⟨le_rfl,fun _=>0,fun _=>le_rfl,measurable_const,integrable_zero _ _ _,
    by simp,.of_forall fun _ _=>?_⟩
  rw [mul_zero]
  exact Bound.zero

variable {I:Type}
theorem Bound.sum {P U:I→ℝ} {f:I→Sign→ℂ} (h:∀ i,Bound (P i) (U i) (f i)) (s:Finset I):
    Bound (∑ i∈s,P i) (∑ i∈s,U i) (fun z=>∑ i∈s,f i z):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using Bound.zero
  | @insert i s g k=>
    simp only [Finset.sum_insert g]
    exact (h i).add k

theorem Pulse.sum {P:I→ℝ} {f:I→Path Ω} (h:∀ i,Pulse μ c (P i) (f i)) (s:Finset I):
    Pulse μ c (∑ i∈s,P i) (fun x t z=>∑ i∈s,f i x t z):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (Pulse.zero (c:=c) (μ:=μ))
  | @insert i s g k=>
    simp only [Finset.sum_insert g]
    exact (h i).add k

theorem Bound.limit {l:Filter I} [l.NeBot] {P U:I→ℝ} {f:I→Sign→ℂ} {g:Sign→ℂ}
    (h:∀ i,Bound (P i) (U i) (f i))
    (a:Tendsto P l (𝓝 p)) (b:Tendsto U l (𝓝 q))
    (t:∀ s,Tendsto (fun i=>f i s) l (𝓝 (g s))):Bound p q g:=by
  have d (s:Sign):= (t s).sub (t none)
  exact ⟨fun s=>le_of_tendsto_of_tendsto' (t s).norm a (fun i=>(h i).size _),
    fun s=>le_of_tendsto_of_tendsto' ((d s).norm.pow 2) (a.mul b) (fun i=>(h i).step _),
    le_of_tendsto_of_tendsto' ((d up).add (d down)).norm b (fun i=>(h i).second)⟩

end Fluctuation
end UV.HeatBulk
