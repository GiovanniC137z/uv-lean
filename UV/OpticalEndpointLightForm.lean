import UV.OpticalEndpointLightQuadratures

/-! Sum of the rest form, free number energy and the full positive magnetic square. Level zero contributes the vacuum contraction. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

abbrev Tri (V Z:Type) [NormedAddCommGroup V] [NormedAddCommGroup Z]:=
  WithLp 2 (Ladder V × WithLp 2 (Ladder Z × Ladder Z))

def into:M.D→ₗ[ℂ]Tri V Z where
  toFun x:=WithLp.toLp 2 (x.val,WithLp.toLp 2 (((√M.k:ℝ):ℂ) • M.lower x,M.mark x))
  map_add' x y:=by
    simp only [Submodule.coe_add,map_add,smul_add]
    rfl
  map_smul' c x:=by
    simp only [Submodule.coe_smul_of_tower,map_smul]
    rw [smul_comm];rfl

def q (x y:M.D):ℂ:=⟪M.into x,M.into y⟫
theorem q_eq (x y:M.D):
    M.q x y=⟪x.val,y.val⟫+(M.k:ℂ)*⟪M.lower x,M.lower y⟫+⟪M.mark x,M.mark y⟫:=by
  rw [q,WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪x.val,y.val⟫+(⟪((√M.k:ℝ):ℂ) • M.lower x,((√M.k:ℝ):ℂ) • M.lower y⟫+
    ⟪M.mark x,M.mark y⟫)=_
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,
    Real.mul_self_sqrt M.pos.le,add_assoc]

theorem square (x:M.D):‖M.into x‖^2=‖x.val‖^2+M.k*‖M.lower x‖^2+‖M.mark x‖^2:=by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.val‖^2+(‖((√M.k:ℝ):ℂ) • M.lower x‖^2+‖M.mark x‖^2)=_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,
    sq_sqrt M.pos.le,add_assoc]

theorem domination (x:M.D):‖x.val‖^2+M.k*‖M.lower x‖^2≤‖M.into x‖^2:=by
  rw [M.square]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem first (x:M.D):‖x.val‖≤‖M.into x‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_add_of_nonneg_right (mul_nonneg M.pos.le (sq_nonneg _))).trans (M.domination x)
theorem bound_full (x:M.D):‖M.base x‖≤‖M.into x‖:=(M.base_le x).trans (M.first x)

theorem onto_one:Function.Injective M.into:=by
  intro x y h
  exact Subtype.ext (congrArg (fun z:Tri V Z=>z.ofLp.1) h)

end Mode

end UV.RadialLight
