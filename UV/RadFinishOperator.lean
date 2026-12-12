import UV.RadFinishMatrix

/-! Realize the sum of the actual pair creation form and its adjoint as a
bounded perturbation in the shifted form norm. The direct sum ranges over
every finite set of double occupations. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

namespace Shift
variable (T : Shift P) (m : ℝ)

theorem product_bound (x y : Pair I N) :
    ‖T.directed m x y‖ ≤ 2 * T.total * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · have h := T.smul_left m 0 x y
    simp only [zero_smul,map_zero,zero_mul] at h
    rw [hx,h,norm_zero,norm_zero,mul_zero,zero_mul]
  by_cases hy : y = 0
  · have h := T.smul_right m 0 x y
    simp only [zero_smul,zero_mul] at h
    rw [hy,h,norm_zero,norm_zero,mul_zero]
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hy
  have hh := (T.directed_bound m (((‖x‖⁻¹:ℝ):ℂ) • x) (((‖y‖⁻¹:ℝ):ℂ) • y)).2
  rw [T.smul_left,T.smul_right,norm_mul,norm_mul,RCLike.norm_conj,norm_smul,norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne',inv_mul_cancel₀ hq.ne',
    one_pow] at hh
  field_simp at hh
  linarith

def formRow (x : Pair I N) : StrongDual ℂ (Pair I N) :=
  let B : Pair I N →ₗ[ℂ] ℂ :=
    { toFun := T.directed m x
      map_add' := T.add_right m x
      map_smul' := fun c y => T.smul_right m c x y }
  B.mkContinuous (2*T.total*‖x‖) (T.product_bound m x)

def repr (x : Pair I N) : Pair I N := (toDual ℂ _).symm (T.formRow m x)

theorem repr_apply (x y : Pair I N) : ⟪T.repr m x,y⟫ = T.directed m x y :=
  toDual_symm_apply

theorem repr_norm (x : Pair I N) : ‖T.repr m x‖ ≤ 2*T.total*‖x‖ := by
  rw [repr, LinearIsometryEquiv.norm_map]
  exact (T.formRow m x).opNorm_le_bound
    (mul_nonneg (mul_nonneg (by norm_num) T.total_nn) (norm_nonneg _)) (T.product_bound m x)

def U : Pair I N →L[ℂ] Pair I N :=
  let B : Pair I N →ₗ[ℂ] Pair I N :=
    { toFun := T.repr m
      map_add' := by
        intro x y
        apply ext_inner_right ℂ
        intro z
        rw [T.repr_apply,inner_add_left,T.repr_apply,T.repr_apply,T.add_left]
      map_smul' := by
        intro c x
        apply ext_inner_right ℂ
        intro z
        rw [T.repr_apply, RingHom.id_apply,inner_smul_left,T.repr_apply,T.smul_left] }
  B.mkContinuous (2*T.total) (T.repr_norm m)

theorem U_norm : ‖T.U m‖ ≤ 2*T.total :=
  (T.U m).opNorm_le_bound (mul_nonneg (by norm_num) T.total_nn) (T.repr_norm m)

def interaction : Pair I N →L[ℂ] Pair I N := T.U m + (T.U m).adjoint

theorem interaction_pair (x y : Pair I N) :
    ⟪x, T.interaction m y⟫ = T.directed m x y + conj (T.directed m y x) := by
  rw [interaction, add_apply,inner_add_right,adjoint_inner_right,← inner_conj_symm x (T.U m y),
    add_comm]
  change ⟪T.repr m x,y⟫ + conj ⟪T.repr m y,x⟫ = _
  rw [T.repr_apply,T.repr_apply]

theorem hermitian (x y : Pair I N) :
    ⟪T.interaction m x,y⟫ = ⟪x,T.interaction m y⟫ := by
  rw [interaction,add_apply,add_apply,inner_add_left,inner_add_right,
    adjoint_inner_left,adjoint_inner_right,add_comm]

theorem small_norm : ‖T.interaction m‖ < 1 := by
  apply lt_of_le_of_lt (norm_add_le ..)
  rw [adjoint.norm_map]
  have h : 4*T.total < 1 := T.small
  linarith [T.U_norm m]

def base : Form (Pair I N) (carrier (J S R m T.large)) :=
  liftForm _ (J_compact S R m T.large) (J_injective S R m T.large)
    (T.interaction m) (T.small_norm m) (T.hermitian m)

theorem base_energy (x : Pair I N) :
    (T.base m).energy x = ‖x‖^2 + 2 * (T.directed m x x).re := by
  change (⟪x,x + T.interaction m x⟫).re = _
  rw [inner_add_right,T.interaction_pair,Complex.add_re,self_re,Complex.add_re,
    Complex.conj_re,two_mul]

/-- Removing the artificial shift restores the exact normal and kinetic sum. -/
theorem physical_energy (x : Pair I N) :
    let u := J S R m T.large x
    Summable (fun p => free S R m p * ‖u p‖^2) ∧
      (T.base m).energy x - T.L * ‖u‖^2 =
        (∑' p, free S R m p * ‖u p‖^2) + 2*(T.directed m x x).re := by
  intro u
  have hsum := (weighted_sum S R m T.large x).sub ((sq_coords u).mul_left T.L)
  have h : HasSum (fun p => free S R m p * ‖u p‖^2) (‖x‖^2 - T.L * ‖u‖^2) :=
    hsum.congr_fun fun p => by unfold u; ring
  rw [h.tsum_eq,T.base_energy]
  exact ⟨h.summable,by ring⟩

end Shift
end UV.RadFinish
