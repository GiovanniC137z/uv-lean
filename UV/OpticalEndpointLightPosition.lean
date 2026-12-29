import UV.OpticalEndpointLightScalar

/-! The free ground transform identifies the product ground with 1. Modulus has strictly positive overlap with that vector. Multiplication by the real selected coefficient is self-adjoint and preserves the modulus comparison. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

open ContinuousLinearMap

theorem Factor.self (D:Factor P):adjoint D.op=D.op:=by
  refine ContinuousLinearMap.ext fun f=>ext_inner_left ℂ fun g=>?_
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.op_at f,D.op_at g] with w a b
  rw [RCLike.inner_apply,RCLike.inner_apply,a,b,map_mul,Complex.conj_ofReal]
  ring

theorem Factor.preserve (D:Factor P) (f:State P):‖D.op (positive f)‖=‖D.op f‖:=by
  apply equal_size
  filter_upwards [D.op_at f,D.op_at (positive f),positive_at f] with w a b c
  simp [a,b,c]

theorem inner_mono (f g u v:State P) (h:∀ᵐ w ∂P,⟪f w,g w⟫.re≤⟪u w,v w⟫.re):
    ⟪f,g⟫.re≤⟪u,v⟫.re:=by
  rw [L2.inner_def,L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner f g),
    ←integral_re (L2.integrable_inner u v)]
  exact integral_mono_ae (L2.integrable_inner (𝕜:=ℂ) f g).re (L2.integrable_inner (𝕜:=ℂ) u v).re h

theorem Factor.better (D:Factor P) (f g:State P):
    ⟪D.op f,D.op g⟫.re≤⟪D.op (positive f),D.op (positive g)⟫.re:=by
  apply inner_mono
  filter_upwards [D.op_at f,D.op_at g,D.op_at (positive f),D.op_at (positive g),
    positive_at f,positive_at g] with w a b c d e h
  rw [a,b,c,d,e,h,RCLike.inner_apply,RCLike.inner_apply,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,mul_mul_mul_comm,mul_mul_mul_comm (D.G w:ℂ) (‖g w‖:ℂ),
    ←Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq ?_) (mul_self_nonneg _)
  rw [norm_mul,RCLike.norm_conj]

variable [IsProbabilityMeasure P]
def vacuum (P:Measure Ω) [IsProbabilityMeasure P]:State P:=Lp.const 2 P (1:ℂ)
theorem vacuum_at:∀ᵐ w ∂P,vacuum P w=1:=Lp.coeFn_const _ _ _
theorem vacuum_norm:‖vacuum P‖=1:=by simp [vacuum,Lp.norm_const 2 P (1:ℂ) (by norm_num)]

theorem overlap {f:State P} (n:f≠0):⟪positive f,vacuum P⟫≠0:=by
  intro z
  have k:⟪positive f,vacuum P⟫=(∫ w,(‖f w‖:ℂ) ∂P):=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [positive_at f,vacuum_at] with w h a
    rw [h,a,RCLike.inner_apply,Complex.conj_ofReal,one_mul]
  rw [integral_complex_ofReal] at k
  apply n
  apply Lp.ext
  have e:=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w=>norm_nonneg (f w))
    ((Lp.memLp f).integrable (by norm_num)).norm).mp (by simpa [k] using z)
  filter_upwards [e,Lp.coeFn_zero ℂ 2 P] with w h b
  exact (norm_eq_zero.mp h).trans b.symm


end UV.RadialLight
