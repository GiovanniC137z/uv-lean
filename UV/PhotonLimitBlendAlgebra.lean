import UV.PhotonLimitBlend

/-! Real linear operations and eventually valid inequalities under receding finite convex combinations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace ConvexLimit
namespace Blend

variable {n:ℕ} (B:Blend n)
theorem lin (c:ℝ) (f:ℕ→ℝ):B.avg (fun i=>c*f i)=c*B.avg f:=by
  simp only [scalar,Finset.mul_sum,mul_left_comm]
theorem right (c:ℝ) (f:ℕ→ℝ):B.avg (fun i=>f i*c)=B.avg f*c:=by
  simp only [scalar,Finset.sum_mul,mul_assoc]
theorem diff (f g:ℕ→ℝ):B.avg (fun i=>f i-g i)=B.avg f-B.avg g:=by
  simp only [scalar,mul_sub,Finset.sum_sub_distrib]
theorem sum {I:Type} (s:Finset I) (f:ℕ→I→ℝ):
    B.avg (fun i=>∑ j∈s,f i j)=∑ j∈s,B.avg (fun i=>f i j):=by
  simp only [scalar,Finset.mul_sum]
  exact Finset.sum_comm
theorem within {f:ℕ→ℝ} {c:ℝ} (b:∀ i,n≤ i→|f i|≤c):|B.avg f|≤c:=by
  have z:=B.order (g:=fun _=>c) (f:=fun i=>|f i|) b
  rw [B.constant,scalar] at z
  rw [scalar]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa only [abs_mul,abs_of_nonneg (B.nn _)] using z
variable {r:ℕ→ℕ} (a:Tendsto r atTop atTop) (D:∀ n,Blend (r n))
include a
theorem preserves {f g:ℕ→ℝ} (h:∀ᶠ i in atTop,f i≤g i):
    ∀ᶠ n in atTop,(D n).avg f≤(D n).avg g:=by
  obtain ⟨k,b⟩:=eventually_atTop.mp h
  filter_upwards [a.eventually (eventually_ge_atTop k)] with n p
  exact (D n).order fun i l=>b _ (p.trans l)
theorem bounded {f:ℕ→ℝ} {c:ℝ} (h:∀ᶠ i in atTop,|f i|≤c):
    ∀ᶠ n in atTop,|(D n).avg f|≤c:=by
  obtain ⟨k,b⟩:=eventually_atTop.mp h
  filter_upwards [a.eventually (eventually_ge_atTop k)] with n p
  exact (D n).within fun i l=>b _ (p.trans l)

end Blend
end ConvexLimit
end UV.PhotonLimit
