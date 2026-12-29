import UV.OpticalEndpointLightDomain

/-! Real-mode creation, annihilation and the two conjugate quadratures at occupation n. The following formulas hold on the whole form domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def raise:M.D→ₗ[ℂ]Ladder Z where
  toFun x:=⟨inc (M.base x),seq_of_sum _ (M.inc_sq x).summable⟩
  map_add' x y:=lp.ext <| funext fun i=>by
    change (amp i:ℂ) • (M.base (x+y) (i-1))=_+_
    rw [map_add,lp.coeFn_add,Pi.add_apply,smul_add];rfl
  map_smul' c x:=lp.ext <| funext fun i=>by
    change (amp i:ℂ) • (M.base (c • x) (i-1))=_
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_comm];rfl

def lower:M.D→ₗ[ℂ]Ladder Z where
  toFun x:=⟨dec (M.base x),seq_of_sum _ (M.dec_sq x).summable⟩
  map_add' x y:=lp.ext <| funext fun i=>by
    change (amp (i+1):ℂ) • (M.base (x+y) (i+1))=_+_
    rw [map_add,lp.coeFn_add,Pi.add_apply,smul_add];rfl
  map_smul' c x:=lp.ext <| funext fun i=>by
    change (amp (i+1):ℂ) • (M.base (c • x) (i+1))=_
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_comm];rfl

def Y:=M.raise-M.lower
def P:=M.raise+M.lower
def mark: M.D→ₗ[ℂ]Ladder Z:=(liftOp M.field).comp M.Y
theorem potential_at (x:M.D) (i:ℕ):M.mark x i=M.field (inc (M.base x) i-dec (M.base x) i):=rfl
theorem up_mass (x:M.D):‖M.raise x‖^2=‖M.lower x‖^2+‖M.base x‖^2:=by
  rw [(squares (M.lower x)).unique (M.dec_sq x)]
  exact (squares (M.raise x)).unique (M.inc_sq x)

theorem commutator (x:M.D):⟪M.Y x,M.P x⟫.re=‖M.base x‖^2:=by
  rw [Y,P,LinearMap.sub_apply,LinearMap.add_apply,inner_add_right,inner_sub_left,inner_sub_left,
    Complex.add_re,Complex.sub_re,Complex.sub_re,←RCLike.re_eq_complex_re,
    ←norm_sq_eq_re_inner,←norm_sq_eq_re_inner,
    inner_re_symm (M.raise x),M.up_mass]
  ring

end Mode

end UV.RadialLight
