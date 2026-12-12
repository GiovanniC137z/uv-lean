import UV.AngularSectorBoundKernel

/-! Accretivity of the actual compression for arbitrary endpoint vectors.
The normalization T†T = A₀ I enters only in the last step. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace UV.SectorPlane.Angular

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {m A : ℝ} {C : H →L[ℂ] H}

theorem compressed_scale {T : S →L[ℂ] H} (hT : T.adjoint.comp T = (A:ℂ) • 1) (x : S) :
    ‖T x‖^2 = A * ‖x‖^2 := by
  have he : T.adjoint (T x) = (A:ℂ) • x := DFunLike.congr_fun hT x
  have hh := adjoint_inner_right T x (T x)
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  simpa [pow_two] using congrArg Complex.re hh.symm

omit [CompleteSpace H] in
theorem middle_norm (hc : ‖C‖ ≤ 1/m) (y : H) :
    ‖C y‖ ≤ ‖y‖/m := by
  exact (C.le_opNorm y).trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg y)).trans_eq
    (by ring))

/-- The sharper real bound includes zero momentum. -/
theorem real_bound (hm : 0 < m) (hC : IsSelfAdjoint C) (hc : ‖C‖ ≤ 1/m)
    {T : S →L[ℂ] H} (hT : T.adjoint.comp T = (A:ℂ) • 1) (r : ℝ) (x : S) :
    A/(1+(|r|/m)^2) * ‖x‖^2 ≤
      (inner ℂ x (compressed C hC T r (real_ok r) x)).re := by
  let y := middle C hC r (real_ok r) (T x)
  obtain ⟨he,hf⟩ := real_identity C hC T r x
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← compressed_scale hT,hf]
  have hn := (sq_le_sq₀ (norm_nonneg (C y)) (div_nonneg (norm_nonneg y) hm.le)).mpr (middle_norm hc y)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hn (sq_nonneg |r|)) _).trans_eq ?_
  change ‖y‖^2 + |r|^2 * (‖y‖/m)^2 = ‖y‖^2*(1+(|r|/m)^2)
  ring

/-- The sector lower bound is valid throughout the open right half-plane. -/
theorem sector_bound (hm : 0 < m) (hC : IsSelfAdjoint C) (hc : ‖C‖ ≤ 1/m)
    {T : S →L[ℂ] H} (hT : T.adjoint.comp T = (A:ℂ) • 1) {z : ℂ} (hz : 0 < z.re)
    (x : S) :
    A*z.re/(1+‖z‖/m)^2 * ‖x‖^2 ≤
      (z * inner ℂ x (compressed C hC T z (.inr hz.ne') x)).re := by
  let y := middle C hC z (.inr hz.ne') (T x)
  have he : y + (Complex.I*z) • C y = T x := middle_inverse C hC _ _ (T x)
  have hv : ‖T x‖ ≤ (1+‖z‖/m)*‖y‖ := by
    rw [←he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (middle_norm hc y)
      (norm_nonneg z)) _).trans_eq (by ring)
  have hq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [compressed_scale hT,mul_pow] at hq
  rw [quadratic_identity, div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change A*z.re*‖x‖^2 ≤ z.re * ‖y‖^2 * (1+‖z‖/m)^2
  linear_combination z.re * hq

end UV.SectorPlane.Angular
