import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! Covariance comparison in the free metric.

The scalar observable lives in the centered real L² space H. The constant
whitened test and gradient fields live in F. Keeping these spaces separate
allows the photon probe to have zero scalar component in the joint metric.
The hypotheses below expose the integration by parts and Bochner inputs
needed from each projected density. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace UV.ZeroMean

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
theorem score_lower {δ : ℝ} (hδ : 0 ≤ δ) (u : F) (f score : H)
    (hcov : ⟪f, score⟫_ℝ = ‖u‖ ^ 2)
    (hscore : ‖score‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2) :
    ‖u‖ ^ 2 / (1 + δ) ≤ ‖f‖ ^ 2 := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + δ)]
  rcases (sq_nonneg ‖u‖).eq_or_lt with h | h
  · rw [← h]
    positivity
  have hcs := real_inner_mul_inner_self_le f score
  rw [hcov, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  apply le_of_mul_le_mul_right _ h
  exact hcs.trans ((mul_le_mul_of_nonneg_left hscore (sq_nonneg ‖f‖)).trans_eq
    (mul_assoc _ _ _).symm)

/-- One test of the weighted Laplacian. D is the integrated squared
Hilbert-Schmidt norm of the second derivative and B the Hessian term. -/
theorem bochner_test {δ B D : ℝ} (hδ : δ < 1) (u p : F) (f g : H)
    (hibp : ⟪f, g⟫_ℝ = ⟪u, p⟫_ℝ) (hid : ‖g‖ ^ 2 = D + B)
    (hd : 0 ≤ D) (hb : (1 - δ) * ‖p‖ ^ 2 ≤ B) :
    (1 - δ) * ⟪f, g⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖g‖ ^ 2 := by
  have hcs := real_inner_mul_inner_self_le u p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [hibp, sq ⟪u, p⟫_ℝ]
  calc
    _ ≤ (1 - δ) * (‖u‖ ^ 2 * ‖p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hδ.le)
    _ = ‖u‖ ^ 2 * ((1 - δ) * ‖p‖ ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (sq_nonneg _)

/-- The upper estimate only needs approximation of this particular
centered observable by the range. No inverse operator is postulated. -/
theorem bochner_upper {δ : ℝ} (hδ : δ < 1) (u : F) (f : H)
    (p : ℕ → F) (g : ℕ → H) (B D : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝 f))
    (hibp : ∀ n, ⟪f, g n⟫_ℝ = ⟪u, p n⟫_ℝ)
    (hid : ∀ n, ‖g n‖ ^ 2 = D n + B n)
    (hd : ∀ n, 0 ≤ D n) (hb : ∀ n, (1 - δ) * ‖p n‖ ^ 2 ≤ B n) :
    ‖f‖ ^ 2 ≤ ‖u‖ ^ 2 / (1 - δ) := by
  have hi : Tendsto (fun n => ⟪f, g n⟫_ℝ) atTop (𝓝 ⟪f, f⟫_ℝ) :=
    tendsto_const_nhds.inner hg
  have ht : (1 - δ) * ⟪f, f⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖f‖ ^ 2 :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hi.pow 2))
      (tendsto_const_nhds.mul (hg.norm.pow 2))
      fun n => bochner_test hδ u (p n) f (g n) (hibp n) (hid n) (hd n) (hb n)
  rw [real_inner_self_eq_norm_sq] at ht
  rw [le_div_iff₀ (sub_pos.mpr hδ)]
  rcases (sq_nonneg ‖f‖).eq_or_lt with hf | hf
  · rw [← hf, zero_mul]
    exact sq_nonneg _
  apply le_of_mul_le_mul_right _ hf
  calc
    _ = (1 - δ) * (‖f‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := ht

/-- Passing both covariance forms to a common limit requires no strict
convexity at the limit and works for nets of projections or boxes. -/
theorem limit_comparison {ι : Type*} {l : Filter ι} [l.NeBot]
    {A C : ι → ℝ} {a c b : ℝ} (ha : Tendsto A l (𝓝 a))
    (hc : Tendsto C l (𝓝 c)) (h : ∀ᶠ i in l, A i / b ≤ C i) :
    a / b ≤ c :=
  le_of_tendsto_of_tendsto (ha.div_const b) hc h

theorem limit_upper {ι : Type*} {l : Filter ι} [l.NeBot]
    {A C : ι → ℝ} {a c b : ℝ} (ha : Tendsto A l (𝓝 a))
    (hc : Tendsto C l (𝓝 c)) (h : ∀ᶠ i in l, C i ≤ A i / b) :
    c ≤ a / b :=
  le_of_tendsto_of_tendsto hc (ha.div_const b) h

/-- A nonzero fundamental mode p = k/R with fixed k. The lower
comparison alone forces growth even outside the convexity window. -/
theorem first_mode_diverges {k δ : ℝ} (hk : k ≠ 0) (hδ : 0 ≤ δ)
    {C : ℝ → ℝ}
    (h : ∀ R : ℝ, 1 ≤ R → (1 / (k / R) ^ 2) / (1 + δ) ≤ C R) :
    Tendsto C atTop atTop := by
  have he : 0 < k ^ 2 * (1 + δ) := by positivity
  have ht : Tendsto (fun R : ℝ => R ^ 2 / (k ^ 2 * (1 + δ))) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_div_const he
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [div_mul_eq_div_div]
  have hlow := h R hR
  rw [div_pow, one_div, inv_div] at hlow
  exact hlow

end UV.ZeroMean
