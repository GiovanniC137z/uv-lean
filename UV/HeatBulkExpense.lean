import UV.HeatBulkArrays

/-! Expected cost of a random nonnegative matrix, and passage through a deterministic kernel. All products still use the same sample. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}


def NN (P:Table I):Prop:=∀ i j,0≤P i j
def Incurs (μ:Measure Ω) (P:Table I) (X:Ω→Table I):Prop:=
  ∀ i j,(∀ x,0≤X x i j) ∧ Measurable (fun x=>X x i j) ∧ Integrable (fun x=>X x i j) μ ∧
    (∫ x,X x i j ∂μ)≤P i j
variable {P Q:Table I} {X Y:Ω→Table I}

theorem NN.add (a:NN P) (b:NN Q):NN (P+Q):=fun _ _=>add_nonneg (a ..) (b ..)
theorem NN.mul [Fintype I] (a:NN P) (b:NN Q):NN (P*Q):=by
  intro i j;rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun _ _=>mul_nonneg (a ..) (b ..)

namespace Incurs
variable (h:Incurs μ P X)
include h
theorem nn (x:Ω): NN (X x):=fun i j=>(h i j).1 x
theorem base:NN P:=fun i j=>(integral_nonneg (h i j).1).trans (h i j).2.2.2
theorem add (g:Incurs μ Q Y):Incurs μ (P+Q) (X+Y):=by
  intro i j
  obtain ⟨a,m,u,b⟩:=h i j
  obtain ⟨e,n,v,d⟩:=g i j
  refine ⟨fun _=>add_nonneg (a _) (e _),m.add n,u.add v,?_⟩
  simp only [Pi.add_apply,Matrix.add_apply,integral_add u v]
  exact add_le_add b d

variable [Fintype I]
theorem right (b:NN Q):Incurs μ (P*Q) (fun x=>X x*Q):=by
  intro i j
  have u (k:I):Integrable (fun x=>X x i k*Q k j) μ:=(h i k).2.2.1.mul_const _
  simp only [Matrix.mul_apply]
  refine ⟨fun x=>Finset.sum_nonneg fun _ _=>mul_nonneg (h.nn x ..) (b ..),
    Finset.measurable_sum _ fun _ _=>(h _ _).2.1.mul_const _,
    integrable_finset_sum _ fun _ _=>u _,?_⟩
  rw [integral_finset_sum _ fun k _=>u k]
  apply Finset.sum_le_sum
  intro k _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h i k).2.2.2 (b ..)

theorem left (b:NN Q):Incurs μ (Q*P) (fun x=>Q*X x):=by
  intro i j
  have u (k:I):Integrable (fun x=>Q i k*X x k j) μ:=(h k j).2.2.1.const_mul _
  simp only [Matrix.mul_apply]
  refine ⟨fun x=>Finset.sum_nonneg fun _ _=>mul_nonneg (b ..) (h.nn x ..),
    Finset.measurable_sum _ fun _ _=>measurable_const.mul (h _ _).2.1,
    integrable_finset_sum _ fun _ _=>u _,?_⟩
  rw [integral_finset_sum _ fun k _=>u k]
  apply Finset.sum_le_sum
  intro k _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h k j).2.2.2 (b ..)
end Incurs

end Fluctuation
end UV.HeatBulk
