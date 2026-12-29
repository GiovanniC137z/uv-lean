import UV.HeatBulkInverseBudget
import UV.HeatBulkProduct

/-! The exact resolvent identity applied twice. No smallness restriction on the background and no convergence of a hopping series are needed. -/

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
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


variable {A:Sign→Mat I} {t:ℝ}
omit [Fintype I] [DecidableEq I] in
theorem Estimates.first (h:Estimates c K U A) (u:NN U) (d:0≤c) (s:Sign):
    Square K (c • U) (A s-A none):=
  ⟨fun i j=>(h i j).nn,fun i j=>mul_nonneg d (u i j),fun i j=>(h i j).step s⟩

theorem Estimates.inverse (h:Estimates c K U A) (u:NN U) (d:0≤c)
    (k:∀ s,Skew (A s)) (ht:t∈Icc (0:ℝ) 1) (r:∀ s,Below (inverseAt (A s) t) P):
    Estimates c (reserveTable P K) (limitTable P K U) (fun s=>inverseAt (A s) t):=by
  have p:NN P:=(r none).nonneg
  have l:NN K:=fun i j=>(h i j).nn
  have z:Below ((A up-A none)+(A down-A none)) (c • U):=fun i j=>(h i j).second
  have g:=bound_gap (k none) (k up) (k down) ht (r none) (r up) (r down) l
    (h.first u d up).sq (h.first u d down).sq z
  rw [scalar_table] at g
  intro i j
  refine ⟨fun s=>(r s i j).trans (reserve p l i j).1,fun s=>?_,?_⟩
  · have q:=(((of_below (r none)).mul (h.first u d s)).mul (of_below (r s))).scale ht
    rw [←inverse_diff (k none) (k s),Matrix.mul_smul,smul_mul_assoc] at q
    refine (q.sq i j).trans (mul_le_mul (reserve p l i j).2 ?_ (q.right i j)
      ((p i j).trans (reserve p l i j).1))
    exact mul_le_mul_of_nonneg_left (singles p l u i j) d
  have e (s:Sign):inverseAt (A s) t-inverseAt (A none) t=
      -(t:ℂ) • (response (A s) t-response (A none) t):=by
    rw [response_diff (k none) (k s),inverse_diff (k none) (k s)]
  have m:=(g.scale ht) i j
  change ‖((inverseAt (A up) t-inverseAt (A none) t)+
    (inverseAt (A down) t-inverseAt (A none) t)) i j‖≤_
  rw [e,e,←smul_add,neg_smul,Matrix.neg_apply,norm_neg]
  exact m

end Fluctuation
end UV.HeatBulk
