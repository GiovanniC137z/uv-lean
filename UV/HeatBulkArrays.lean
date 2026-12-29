import UV.HeatBulkAddition

/-! The two-background estimates are stable under finite matrix multiplication. Only one common exceptional set is discarded for all entries. -/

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


abbrev ArrayField (Ω I:Type):=Ω→Radius→Sign→Mat I
def Stable (μ:Measure Ω) (c:ℝ) (P:Table I) (F:ArrayField Ω I):Prop:=
  ∀ i j,Pulse μ c (P i j) (fun x t s=>F x t s i j)
variable {P Q:Table I} {A B:ArrayField Ω I}
namespace Stable
variable (h:Stable μ c P A) (l:Stable μ c Q B)
include h
theorem nn (i j:I):0≤P i j:=(h i j).1
theorem grow (e:∀ i j,P i j≤Q i j):Stable μ c Q A:=fun i j=>(h i j).grow (e i j)
include l in
theorem add:Stable μ c (P+Q) (A+B):=fun i j=>(h i j).add (l i j)

theorem contract {z:Radius→ℂ} (b:∀ t,‖z t‖≤1):
    Stable μ c P (fun x t s=>z t • A x t s):=by
  intro i j
  exact ((h i j).scale b).grow (one_mul _).le

include l in
theorem sub:Stable μ c (P+Q) (A-B):=by
  intro i j
  have a:=(l i j).scale (a:=1) (z:=fun _=>(-1:ℂ)) (by simp)
  simpa only [Pi.sub_apply,Matrix.sub_apply,one_mul,neg_one_mul,sub_eq_add_neg] using
    (h i j).add a

include l in
theorem mul [Fintype I]:Stable μ c ((4:ℝ) • (P*Q)) (A*B):=by
  intro i j
  have a:=Pulse.sum (fun k=>(h i k).mul (l k j)) Finset.univ
  simp only [Matrix.smul_apply,smul_eq_mul,Pi.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  exact a
end Stable

end Fluctuation
end UV.HeatBulk
