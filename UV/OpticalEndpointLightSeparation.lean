import UV.OpticalEndpointLightCovariance

/-! Separate one oscillator on the whole form domain. The first summand is the remaining shifted form on each occupation, with the free reference −k/2. The coordinate and momentum squares use conjugate quadratures. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def momentum (x:M.D):Ladder Z:=((√(M.k/2):ℝ):ℂ) • M.P x

theorem split_norm (x:M.D):‖M.P x‖^2+‖M.Y x‖^2=4*‖M.lower x‖^2+2*‖M.base x‖^2:=by
  rw [P,Y,LinearMap.add_apply,LinearMap.sub_apply,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),M.up_mass]
  ring

theorem momentum_sq (x:M.D):‖M.momentum x‖^2=M.k/2*‖M.P x‖^2:=by
  have k:=M.pos
  rw [momentum,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt (by positivity)]

theorem scale_sq (x:H):‖(Complex.I/((√(2*M.k):ℝ):ℂ)) • x‖^2=(2*M.k)⁻¹*‖x‖^2:=by
  have k:=M.pos
  rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    one_div,mul_pow,inv_pow,sq_sqrt (by positivity)]

variable [CompleteSpace Z]
def spring:Z→L[ℂ]Z:=(M.k:ℂ) • ((M.k:ℂ) • ContinuousLinearMap.id ℂ Z+(4:ℂ) • M.B)
theorem force_eq (v:Z):M.spring v=M.forceMap v:=rfl

theorem force_cost (v:Ladder Z):
    ⟪liftOp M.spring v,v⟫.re=M.k^2*‖v‖^2+4*M.k*‖liftOp M.field v‖^2:=by
  have a:liftOp M.spring v=(M.k:ℂ) • ((M.k:ℂ) • v+(4:ℂ) • liftOp M.B v):=rfl
  rw [a,inner_smul_left,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
    map_ofNat,Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul,
    show (4:ℂ)=(↑(4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,M.lift_adj,
    ←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner,←norm_sq_eq_re_inner]
  ring

theorem coordinate_cost (x:M.D):⟪liftOp M.spring (M.coordinate x),M.coordinate x⟫.re=
    M.k/2*‖M.Y x‖^2+2*‖M.mark x‖^2:=by
  rw [M.force_cost,coordinate,map_smul,M.scale_sq,M.scale_sq]
  change _=M.k/2*‖M.Y x‖^2+2*‖liftOp M.field (M.Y x)‖^2
  have k:=M.pos
  field_simp
  ring

theorem separate (x:M.D):‖M.into x‖^2=
    (‖x.val‖^2-M.k/2*‖M.base x‖^2)+
    ‖M.momentum x‖^2/2+⟪liftOp M.spring (M.coordinate x),M.coordinate x⟫.re/2:=by
  rw [M.square,M.momentum_sq,M.coordinate_cost]
  linarith only [congrArg (fun t=>M.k*t) (M.split_norm x)]

end Mode

end UV.RadialLight
