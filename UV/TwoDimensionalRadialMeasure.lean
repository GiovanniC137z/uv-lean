import UV.RemainingRadialIntegral

/-! The exact two-dimensional transverse measure in the variable t=|y|^2.
The statement is extended-valued and therefore carries no hidden convergence
assumption. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace UV

theorem nonnegative_radial_two (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 2), f ‖y‖) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f r := by
  rw [nonnegative_radial_lintegral volume f hf]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hb : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal Real.pi := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    norm_num
  rw [hb, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) from by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem nonnegative_radial_square_two (f : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f (r ^ 2)) =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t : ℝ in Ioi 0, f t := by
  have hd (r : ℝ) (_hr : r ∈ Ioi 0) :
      HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioi 0) r := by
    simpa using ((hasDerivAt_id r).pow 2).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioi 0) := by
    intro r hr t ht he
    exact (sq_eq_sq₀ hr.le ht.le).mp he
  have himage : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos (show 0 < r from hr)
    · intro ht
      exact ⟨sqrt t, sqrt_pos.mpr ht, sq_sqrt ht.le⟩
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun t : ℝ => ENNReal.ofReal (1 / 2 : ℝ) * f t)
  rw [himage, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hc
  rw [hc]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  dsimp only
  rw [abs_of_pos (mul_pos (by norm_num) hr0), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * r)]
  congr 1
  congr 1
  ring

theorem nonnegative_radial_norm_sq_two (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : EuclideanSpace ℝ (Fin 2), f (‖y‖ ^ 2)) =
      ENNReal.ofReal Real.pi * ∫⁻ t : ℝ in Ioi 0, f t := by
  rw [nonnegative_radial_two (fun r : ℝ => f (r ^ 2)) (hf.comp (measurable_id.pow_const 2)),
    nonnegative_radial_square_two, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  congr 1
  ring

end UV
