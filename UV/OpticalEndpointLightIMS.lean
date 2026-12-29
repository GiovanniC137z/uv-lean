import UV.OpticalEndpointLightCut

/-! Pointwise multiplier identity for the oscillator links and its summable upper bound. The two powers of the difference are essential. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem multiplier (x y z:Ladder H) (w:ℕ→ℝ)
    (p:∀ i,y i=(w i:ℂ) • x i) (t:∀ i,z i=(w i:ℂ) • y i):
    ⟪z,x⟫=⟪y,y⟫:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun i=>?_
  rw [t i,inner_smul_left,Complex.conj_ofReal,←inner_smul_right,p i]

theorem self_re (u:H):⟪u,u⟫.re=‖u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) u).symm
theorem link_residual (x y:H) (a b:ℝ):
    ‖(a:ℂ) • x-(b:ℂ) • y‖^2=
    ⟪(a:ℂ) • (a:ℂ) • x-(b:ℂ) • (b:ℂ) • y,x-y⟫.re+
      (a-b)^2*⟪x,y⟫.re:=by
  rw [←self_re]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.sub_re,
    Complex.conj_ofReal,Complex.re_ofReal_mul]
  rw [←RCLike.re_eq_complex_re,inner_re_symm y x]
  ring

theorem link_cost (x y:H) (a b:ℝ) (g:(a-b)^2≤4):
    ‖(a:ℂ) • x-(b:ℂ) • y‖^2≤
    ⟪(a:ℂ) • (a:ℂ) • x-(b:ℂ) • (b:ℂ) • y,x-y⟫.re+
      2*(‖x‖^2+‖y‖^2):=by
  rw [link_residual]
  refine add_le_add le_rfl ?_
  have h:=mul_le_mul_of_nonneg_left ((Complex.re_le_norm ⟪x,y⟫).trans
    (norm_inner_le_norm ..)) (sq_nonneg (a-b))
  have j:=mul_le_mul_of_nonneg_right g (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  nlinarith only [h,j,sq_nonneg (‖x‖-‖y‖)]

theorem mark_cost (N:ℕ) (x:M.D):
    ‖M.mark (M.cut N x)‖^2≤⟪M.mark (M.cut N (M.cut N x)),M.mark x⟫.re+
      2*(‖M.up x‖^2+‖M.dn x‖^2):=by
  refine hasSum_le ?_ (squares _) ((Complex.reCLM.hasSum
    (lp.hasSum_inner (𝕜:=ℂ) (M.mark (M.cut N (M.cut N x))) (M.mark x))).add
      (((squares (M.up x)).add (squares (M.dn x))).mul_left 2))
  intro i
  simp only [diff,lp.coeFn_sub,Pi.sub_apply,M.cut_up,M.cut_dn,Complex.reCLM_apply]
  exact link_cost _ _ _ _ (weight_gap ..)

end Mode

end UV.RadialLight
