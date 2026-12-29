import UV.HeatBulkExpense

/-! Weighted Cauchy–Schwarz through a noncommuting product. The two bounding matrices have entries in the nonnegative reals. -/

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


structure Square (P Q:Table I) (A:Mat I):Prop where
  left:NN P
  right:NN Q
  sq:∀ i j,‖A i j‖^2≤P i j*Q i j

variable {P Q D E:Table I} {A B:Mat I}

theorem of_below (b:Below A P):Square P P A:=
  ⟨b.nonneg,b.nonneg,fun i j=>(pow_le_pow_left₀ (norm_nonneg _) (b i j) 2).trans_eq (sq _)⟩

theorem sum_squared {f:I→ℂ} {g h:I→ℝ} (g₀:∀ i,0≤g i) (h₀:∀ i,0≤h i)
    (v:∀ i,‖f i‖^2≤g i*h i) (s:Finset I):
    ‖∑ i∈s,f i‖^2≤(∑ i∈s,g i)*(∑ i∈s,h i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s a b=>
    simp only [Finset.sum_insert a]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
      (triangle (g₀ _) (Finset.sum_nonneg fun _ _=>g₀ _) (h₀ _) (Finset.sum_nonneg fun _ _=>h₀ _)
        (v i) b)

theorem Square.mul [Fintype I] (a:Square P Q A) (b:Square D E B):Square (P*D) (Q*E) (A*B):=by
  refine ⟨a.left.mul b.left,a.right.mul b.right,fun i j=>?_⟩
  simp only [Matrix.mul_apply]
  refine sum_squared (fun _=>mul_nonneg (a.left ..) (b.left ..))
    (fun _=>mul_nonneg (a.right ..) (b.right ..)) (fun k=>?_) _
  rw [norm_mul,mul_pow,mul_mul_mul_comm (P i k)]
  exact mul_le_mul (a.sq i k) (b.sq k j) (sq_nonneg _) (mul_nonneg (a.left ..) (a.right ..))

theorem Square.scale (h:Square P Q A) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    Square P Q (-(t:ℂ) • A):=by
  refine ⟨h.left,h.right,fun i j=>?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (pow_le_pow_left₀ (by exact mul_nonneg ht.1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) ht.2) 2).trans (h.sq i j)

end Fluctuation
end UV.HeatBulk
