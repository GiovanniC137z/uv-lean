import UV.OpticalEndpointLightEquations

/-! The magnetic multiplier can be inserted in the equal-time commutator without losing its contraction. The second moment identity uses this exact term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem up_read (x:M.D):‖M.up x‖^2=‖M.dn x‖^2+‖M.read x‖^2:=by
  apply (M.up_sum x).unique
  simpa only [read,image_at,add_mul,one_mul,F] using
    (M.dn_sum x).add (squares (M.read x))
theorem mag_commutator (x:M.D):⟪M.mark x,liftOp M.field (M.P x)⟫.re=‖M.read x‖^2:=by
  rw [diff,P,LinearMap.add_apply,map_add]
  change ⟪M.up x-M.dn x,M.up x+M.dn x⟫.re=_
  rw [inner_add_right,inner_sub_left,inner_sub_left,Complex.add_re,Complex.sub_re,
    Complex.sub_re,self_re,self_re,←RCLike.re_eq_complex_re,inner_re_symm (M.up x),M.up_read]
  ring

variable [CompleteSpace Z]
open ContinuousLinearMap
def B:= (adjoint M.field).comp M.field
def stiffness (x:M.D):Ladder Z:=(M.k:ℂ) • M.Y x+(4:ℂ) • liftOp M.B (M.Y x)
theorem lift_adj (x y:Ladder Z):
    ⟪liftOp M.B x,y⟫=⟪liftOp M.field x,liftOp M.field y⟫:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i=>adjoint_inner_left M.field (y i) (M.field (x i))

theorem bill (x:M.D):⟪M.stiffness x,M.P x⟫.re=
    M.k*‖M.base x‖^2+4*‖M.read x‖^2:=by
  rw [stiffness,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
    map_ofNat,Complex.add_re,Complex.re_ofReal_mul,M.commutator,M.lift_adj]
  change _+((4:ℂ)*⟪M.mark x,liftOp M.field (M.P x)⟫).re=_
  rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,M.mag_commutator]

theorem force {x y:M.D} {U E:ℝ} (a:M.Wave U x) (b:M.Wave E y):
    ⟪M.stiffness x,M.base y⟫=((E-U:ℝ):ℂ)*⟪M.P x,M.base y⟫:=by
  rw [stiffness,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
    map_ofNat,M.lift_adj,Complex.ofReal_sub,M.velocity a b]
  rfl

end Mode

end UV.RadialLight
