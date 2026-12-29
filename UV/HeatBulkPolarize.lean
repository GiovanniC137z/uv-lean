import UV.HeatBulkBulkTail

/-! Sharp operator norm control of a real symmetric operator from its quadratic form. The two vectors are chosen to have the same norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Operator
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sharp (T:E→L[ℝ] E) {c:ℝ} (hc:0≤c)
    (s:∀ x y,⟪T x,y⟫=⟪x,T y⟫) (d:∀ x,|⟪T x,x⟫|≤c*‖x‖^2):‖T‖≤c:=by
  apply T.opNorm_le_bound hc
  intro x
  by_cases h:T x=0
  · rw [h,norm_zero];positivity
  have a:=norm_pos_iff.mpr h
  have b:0<‖x‖:=norm_pos_iff.mpr fun e=>h (by rw [e,map_zero])
  let y:=(‖x‖/‖T x‖) • T x
  have r:‖y‖=‖x‖:=by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity:0≤‖x‖/‖T x‖),
      div_mul_cancel₀ _ a.ne']
  have f:⟪T x,y⟫=‖T x‖*‖x‖:=by
    unfold y
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have g:⟪T y,x⟫=‖T x‖*‖x‖:=by rw [s,real_inner_comm,f]
  have u:=(abs_le.mp (d (x+y))).2
  have v:=(abs_le.mp (d (x-y))).1
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,f,g] at u v
  have z:=parallelogram_law_with_norm ℝ x y
  rw [r] at z
  apply le_of_mul_le_mul_right _ b
  linarith only [u,v,congrArg (c*·) z]

end Operator
end UV.HeatBulk
