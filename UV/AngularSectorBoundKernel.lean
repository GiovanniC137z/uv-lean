import UV.ContinueCayleyCauchy

/-! Spectral inverse for the middle factor of the compressed angular kernel.
C is the self-adjoint operator H^(-1/2) (v · n) H^(-1/2) for one real unit
direction n. The outer map T is H^(-1/2) J. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace UV.SectorPlane.Angular

theorem denominator_ne {z : ℂ} (hz : z = 0 ∨ z.re ≠ 0) (c : ℝ) :
    1 + Complex.I*z*c ≠ 0 := by
  rcases hz with rfl | h
  · simp
  intro he
  have hi := congrArg Complex.im he
  simp at hi
  rcases hi with h'|h'
  · exact h h'
  · simp [h'] at he

theorem sector_scalar {z : ℂ} (hz : 0 < z.re) (c : ℝ) :
    (z / (1 + Complex.I*z*c)).re = z.re / ‖1 + Complex.I*z*c‖^2 := by
  have hne := denominator_ne (Or.inr hz.ne') c
  rw [Complex.div_re,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

def inverseSymbol (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (z : ℂ) (hz : z = 0 ∨ z.re ≠ 0) :
    C(spectrum ℂ C,ℂ) :=
  ⟨fun u => (1 + Complex.I*z*(u:ℂ))⁻¹, by
    apply Continuous.inv₀ (by fun_prop)
    intro u
    have he : ((u:ℂ).re : ℂ) = u := Complex.ext (by simp) (by
      simp [hC.im_eq_zero_of_mem_spectrum u.property])
    exact he ▸ denominator_ne hz (u:ℂ).re⟩

def middle (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (z : ℂ) (hz : z = 0 ∨ z.re ≠ 0) :=
  cfcHom hC.isStarNormal (inverseSymbol C hC z hz)

def compressed (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (T : S →L[ℂ] H)
    (z : ℂ) (hz : z = 0 ∨ z.re ≠ 0) : S →L[ℂ] S :=
  (T.adjoint.comp (middle C hC z hz)).comp T

theorem middle_inverse (C : H →L[ℂ] H) (hC : IsSelfAdjoint C)
    (z : ℂ) (hz : z = 0 ∨ z.re ≠ 0) (v : H) :
    let y := middle C hC z hz v
    y + (Complex.I*z) • C y = v := by
  let P := cfcHom (R:=ℂ) hC.isStarNormal
  let f : C(spectrum ℂ C,ℂ) := (ContinuousMap.id ℂ).restrict _
  have he : (1+(Complex.I*z) • f)*inverseSymbol C hC z hz = 1 := by
    ext u
    change (1+Complex.I*z*(u:ℂ)) * (1+Complex.I*z*(u:ℂ))⁻¹ = 1
    apply mul_inv_cancel₀
    have e : ((u:ℂ).re : ℂ) = u := Complex.ext (by simp) (by
      simp [hC.im_eq_zero_of_mem_spectrum u.property])
    exact e ▸ denominator_ne hz (u:ℂ).re
  have hf : P f = C := cfcHom_id hC.isStarNormal
  have h := congrArg P he
  rw [map_mul,map_add,map_one,map_smul,hf] at h
  exact DFunLike.congr_fun h v

theorem self_real (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (y : H) :
    (inner ℂ y (C y)).im = 0 := by
  have he : conj (inner ℂ y (C y)) = inner ℂ y (C y) :=
    (inner_conj_symm _ _).trans (hC.isSymmetric y y)
  have hh := congrArg Complex.im he
  rw [Complex.conj_im] at hh
  linarith

theorem quadratic_identity (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (T : S →L[ℂ] H)
    (z : ℂ) (hz : z = 0 ∨ z.re ≠ 0) (x : S) :
    (z * inner ℂ x (compressed C hC T z hz x)).re =
      z.re * ‖middle C hC z hz (T x)‖^2 := by
  let y := middle C hC z hz (T x)
  change (z * inner ℂ x (T.adjoint y)).re = z.re * ‖y‖^2
  rw [adjoint_inner_right]
  have he : y + (Complex.I*z) • C y = T x := middle_inverse C hC z hz (T x)
  rw [← he,inner_add_left,inner_smul_left,inner_self_eq_norm_sq_to_K,
    show inner ℂ (C y) y = inner ℂ y (C y) from hC.isSymmetric y y]
  simp [self_real C hC,pow_two]
  ring

theorem real_ok (r : ℝ) : (r:ℂ) = 0 ∨ (r:ℂ).re ≠ 0 := by
  simp only [Complex.ofReal_eq_zero,Complex.ofReal_re]
  exact eq_or_ne _ _

theorem real_identity (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (T : S →L[ℂ] H)
    (r : ℝ) (x : S) :
    let y := middle C hC r (real_ok r) (T x)
    (inner ℂ x (compressed C hC T r (real_ok r) x)).re = ‖y‖^2 ∧
    ‖T x‖^2 = ‖y‖^2 + |r|^2 * ‖C y‖^2 := by
  intro y
  have he : y + (Complex.I*(r:ℂ)) • C y = T x := middle_inverse C hC _ _ (T x)
  constructor
  · change (inner ℂ x (T.adjoint y)).re = ‖y‖^2
    rw [adjoint_inner_right,← he,inner_add_left,inner_smul_left,inner_self_eq_norm_sq_to_K,
      show inner ℂ (C y) y = inner ℂ y (C y) from hC.isSymmetric y y]
    simp [self_real C hC,pow_two]
  rw [←he, norm_add_sq (𝕜:=ℂ),inner_smul_right,norm_smul,norm_mul, Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,one_mul,mul_pow]
  simp [self_real C hC]

end UV.SectorPlane.Angular
