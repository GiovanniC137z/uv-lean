import UV.ZeroKuboCentral

/-! Entrywise domination before any integrations. The mixed pair budget includes both orderings, including repetitions on a single edge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

abbrev Table (I : Type) := Matrix I I ℝ
variable {I : Type} {A B : Mat I} {P Q : Table I}
def Below (A : Mat I) (P : Table I) := ∀ i j, ‖A i j‖≤P i j

theorem Below.nonneg (h : Below A P) (i j : I) : 0≤P i j :=
  (norm_nonneg _).trans (h i j)

theorem Below.add (h : Below A P) (g : Below B Q) : Below (A+B) (P+Q) := by
  intro i j
  rw [Matrix.add_apply,Matrix.add_apply]
  exact (norm_add_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.sub (h : Below A P) (g : Below B Q) : Below (A-B) (P+Q) := by
  intro i j
  rw [Matrix.sub_apply,Matrix.add_apply]
  exact (norm_sub_le ..).trans (add_le_add (h i j) (g i j))

theorem Below.scale (h : Below A P) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Below ((t:ℂ) • A) P := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h i j)

variable [Fintype I]
theorem Below.mul (h : Below A P) (g : Below B Q) : Below (A*B) (P*Q) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun k _ => (norm_mul ..).le.trans
    (mul_le_mul (h i k) (g k j) (norm_nonneg _) (h.nonneg i k))

theorem double_budget {K : Table I} (hk : ∀ i j,0≤K i j) (hq : ∀ i j,0≤Q i j)
    (ha : ∀ i j, ‖A i j‖^2≤K i j*Q i j)
    (hb : Below B P) : Below (double A B) (K*P*Q+Q*P*K) := by
  intro i j
  simp only [double,Matrix.add_apply,Matrix.mul_apply,Finset.sum_mul,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun k _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul]
  have hh : ‖A i l‖*‖A k j‖ ≤ K i l*Q k j + Q i l*K k j := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (hk ..) (hq ..)) (mul_nonneg (hq ..) (hk ..)))
    rw [mul_pow]
    apply (mul_le_mul (ha i l) (ha k j) (sq_nonneg _) (mul_nonneg (hk ..) (hq ..))).trans
    nlinarith only [sq_nonneg (K i l*Q k j),sq_nonneg (Q i l*K k j),
      mul_nonneg (mul_nonneg (hk i l) (hq k j)) (mul_nonneg (hq i l) (hk k j))]
  have hr := mul_le_mul (hb l k) hh (by positivity) (hb.nonneg l k)
  linarith only [hr]

end UV.SlabPhoton.FiniteHop
