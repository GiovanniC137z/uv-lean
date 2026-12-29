import UV.ZeroKuboProduct

/-! For a diagonal Gaussian price, the extremizing linear tilt uses the reciprocal price of each separate entry. This does not require diagonalizing the interaction Hessian. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

variable {I:Type} [Fintype I]
def metric (p x:I→ℝ):=∑ i,p i*x i^2
def dual (p u:I→ℝ):=∑ i,u i^2/p i
def optimum (p u:I→ℝ) (t:ℝ):I→ℝ:=fun i=>t*u i/p i

theorem scalar_bound {a:ℝ} (p:0<a) (t u x:ℝ):
    2*t*(u*x)-a*x^2≤t^2*(u^2/a):=by
  rw [←mul_div_assoc,le_div_iff₀ p]
  nlinarith only [sq_nonneg (a*x-t*u)]

theorem optimized_price {p:I→ℝ} (h:∀ i,0<p i) (u x:I→ℝ) (t:ℝ):
    2*t*pairing u x-metric p x≤t^2*dual p u:=by
  rw [pairing,metric,dual,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _=>scalar_bound (h i) t (u i) (x i)

theorem attaining {p:I→ℝ} (h:∀ i,0<p i) (u:I→ℝ) (t:ℝ):
    2*t*pairing u (optimum p u t)-metric p (optimum p u t)=t^2*dual p u:=by
  rw [pairing,metric,dual,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  have :=h i
  unfold optimum;field_simp;ring

def upperPrice (p:I→ℝ) (i:I):=1+p i
def lowerPrice (p:I→ℝ) (i:I):=1-p i

theorem metric_add (p x:I→ℝ):metric (upperPrice p) x=power x+metric p x:=by
  simp only [metric,upperPrice,power,add_mul,one_mul,Finset.sum_add_distrib]

theorem metric_sub (p x:I→ℝ):metric (lowerPrice p) x=power x-metric p x:=by
  simp only [metric,lowerPrice,power,sub_mul,one_mul,Finset.sum_sub_distrib]

end Source
end UV.HeatBulk
