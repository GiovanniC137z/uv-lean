import UV.OpticalEndpointLightMatrix

/-! Two exact weak oscillator commutators for energy eigenvectors. Their derivation uses the proved regularity on both sides of the form pairing. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

variable {x y:M.D} {U E:ℝ}

theorem move_creator (a:M.Regular x) (b:M.Regular y):
    M.q (M.rise a) y-M.q x (M.fall b)=
      (M.k:ℂ)*⟪M.raise x,M.base y⟫+2*⟪M.mark x,M.read y⟫:=by
  have t:⟪(M.rise a).val,y.val⟫=⟪x.val,(M.fall b).val⟫:=
    adjoint_shift (M.rise_val a) (M.fall_val b)
  have l:=adjoint_shift (M.raise_mark a) (M.lower_mark b)
  rw [inner_add_left,inner_add_right,show ⟪M.read x,M.mark y⟫= -⟪M.mark x,M.read y⟫ by rw [M.magnetic_skew,neg_neg]] at l
  rw [q_eq,q_eq,t,M.occupation_rise a b]
  linear_combination l

theorem left_wave (a:M.Wave U x) (z:M.D):
    M.q x z=(U:ℂ)*⟪M.base x,M.base z⟫:=by
  have s:=congrArg (conj:ℂ→ℂ) (a z)
  rw [map_mul,Complex.conj_ofReal,inner_conj_symm,q,inner_conj_symm] at s
  exact s

theorem shifted_rise (a:M.Wave U x) (b:M.Wave E y):
    ((E:ℂ)-U-M.k)*⟪M.raise x,M.base y⟫=2*⟪M.mark x,M.read y⟫:=by
  have t:=M.move_creator (M.regular a) (M.regular b)
  rw [b _,M.left_wave a,M.rise_base,M.fall_base,←M.creator] at t
  linear_combination t

theorem shifted_fall (a:M.Wave U x) (b:M.Wave E y):
    ((E:ℂ)-U+M.k)*⟪M.lower x,M.base y⟫=2*⟪M.mark x,M.read y⟫:=by
  have t:=congrArg (conj:ℂ→ℂ) (M.shifted_rise b a)
  simp only [map_mul,map_sub,Complex.conj_ofReal,inner_conj_symm,map_ofNat,
    ←M.annihilator,show ⟪M.read x,M.mark y⟫= -⟪M.mark x,M.read y⟫ by rw [M.magnetic_skew,neg_neg]] at t
  linear_combination -t

theorem position (a:M.Wave U x) (b:M.Wave E y):
    ((E:ℂ)-U)*⟪M.Y x,M.base y⟫=(M.k:ℂ)*⟪M.P x,M.base y⟫:=by
  rw [Y,P,LinearMap.sub_apply,LinearMap.add_apply,inner_sub_left,inner_add_left]
  linear_combination M.shifted_rise a b-M.shifted_fall a b

theorem velocity (a:M.Wave U x) (b:M.Wave E y):
    ((E:ℂ)-U)*⟪M.P x,M.base y⟫=(M.k:ℂ)*⟪M.Y x,M.base y⟫+4*⟪M.mark x,M.read y⟫:=by
  rw [Y,P,LinearMap.sub_apply,LinearMap.add_apply,inner_sub_left,inner_add_left]
  linear_combination M.shifted_rise a b+M.shifted_fall a b

end Mode

end UV.RadialLight
