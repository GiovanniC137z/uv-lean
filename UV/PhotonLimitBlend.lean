import UV.PhotonLimitSelection

/-! Positive finite averages supported after a prescribed index. They leave every already convergent sequence unchanged in the limit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Blend (n:ℕ) where
  I:Type
  fin:Fintype I
  i:I→ℕ
  w:I→ℝ
  nn:∀ j,0≤w j
  mass:∑ j,w j=1
  late:∀ j,n≤ i j
attribute [instance] Blend.fin

namespace Blend
variable {n:ℕ} (B:Blend n)

def avg {E:Type} [AddCommGroup E] [Module ℝ E] (f:ℕ→E):=∑ j,B.w j • f (B.i j)
theorem scalar (f:ℕ→ℝ):B.avg f=∑ j,B.w j*f (B.i j):=rfl

theorem realize (f:ℕ→H) {v:H} (h:v∈hull f n):∃ B:Blend n,B.avg f=v:=by
  obtain ⟨I,l,w,z,b,p,u,r⟩:=mem_convexHull_iff_exists_fintype.mp h
  choose i t e using u
  refine ⟨⟨I,l,i,w,b,p,t⟩,?_⟩
  change (∑ j,w j • f (i j))=v
  simpa only [e] using (show (∑ j,w j • z j)=v from r)

theorem constant (a:ℝ):B.avg (fun _=>a)=a:=by
  rw [scalar,←Finset.sum_mul,B.mass,one_mul]
theorem order {f g:ℕ→ℝ} (h:∀ i,n≤ i→f i≤g i):B.avg f≤B.avg g:=
  Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (h _ (B.late j)) (B.nn j)
theorem limit (u:∀ n,Blend n) {f:ℕ→ℝ} {a:ℝ} (h:Tendsto f atTop (𝓝 a)):
    Tendsto (fun n=>(u n).avg f) atTop (𝓝 a):=by
  refine Metric.tendsto_nhds.mpr fun ε p=>?_
  obtain ⟨N,l⟩:=eventually_atTop.1 (Metric.tendsto_nhds.mp h (ε/2) (by linarith))
  filter_upwards [eventually_ge_atTop N] with n b
  have s:∀ i,n≤ i→a-ε/2≤f i ∧ f i≤a+ε/2:=by
    intro i v
    have q:=l i (b.trans v)
    rw [Real.dist_eq] at q
    constructor <;> linarith [abs_lt.mp q]
  have c:=(u n).order (f:=fun _=>a-ε/2) (g:=f) (fun i v=>(s i v).1)
  have d:=(u n).order (g:=fun _=>a+ε/2) (f:=f) (fun i v=>(s i v).2)
  rw [constant] at c d
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end Blend

end ConvexLimit
end UV.PhotonLimit
