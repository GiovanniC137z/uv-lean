import UV.CriticalWilsonCircle

/-! A real tangent inequality and its complex counterpart for curves with a real Hilbert–Schmidt pairing. Only the auxiliary Taylor variable is complex. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000



theorem tangent_error {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ→E} (d:ContDiff ℝ ∞ f) (x u:ℝ) {C:ℝ}
    (b:∀ y,‖iteratedDeriv 2 f y‖≤C) :
    ‖f (x+u) - (f x+u • deriv f x)‖≤C * ‖u‖^2:=by
  let g := fun t => f t - (t-x) • deriv f x
  have hc:0≤C:=(norm_nonneg _).trans (b x)
  have hd:Differentiable ℝ (deriv f):=by
    simpa using d.differentiable_iteratedDeriv 1 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1)
  have hg (t : ℝ) : HasDerivAt g (deriv f t - deriv f x) t := by
    simpa only [one_smul] using
      ((d.differentiable (by simp)) t).hasDerivAt.sub
        (((hasDerivAt_id' t).sub_const x).smul_const (deriv f x))
  have hp (t:ℝ) (ht:t∈ Metric.closedBall x ‖u‖) : ‖deriv g t‖≤C*‖u‖:=by
    rw [(hg t).deriv]
    refine ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (C:=C)
      (fun y _ => hd y) (fun y _ => ?_) (mem_univ x) (mem_univ t)).trans ?_
    · simpa only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using b y
    · exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht) hc
  have H := (convex_closedBall x ‖u‖).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hp (Metric.mem_closedBall_self (norm_nonneg _))
    (show x+u∈Metric.closedBall x ‖u‖ by simp [Metric.mem_closedBall,dist_eq_norm])
  simp only [g,add_sub_cancel_left,sub_self,zero_smul,sub_zero] at H
  rw [show f (x+u)-(f x+u • deriv f x)=f (x+u)-u • deriv f x-f x by abel,sq,←mul_assoc]
  exact H

theorem complex_tangent {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B:E) (h:⟪A,B⟫.im=0) (z:ℂ):
    ‖A+z • B‖^2 ≤ ‖A+z.re • B‖^2+(‖z‖*‖B‖)^2:=by
  rw [←Complex.coe_smul, norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),
    inner_smul_right,inner_smul_right,norm_smul]
  change ‖A‖^2+2*(z*⟪A,B⟫).re+_≤‖A‖^2+2*((z.re:ℂ)*⟪A,B⟫).re+_+_
  rw [Complex.mul_re,Complex.mul_re,Complex.ofReal_re,h,mul_zero,mul_zero]
  linarith only [sq_nonneg ‖(z.re:ℂ) • B‖]


end UV.CriticalWilson
