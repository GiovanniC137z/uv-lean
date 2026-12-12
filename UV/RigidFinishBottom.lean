import UV.RigidFinishForm

/-!
# The charged threshold belongs to the approximate point spectrum

The variational estimate is strengthened to a family of unit approximate
eigenvectors in the original operator domain. The result does not infer
the existence of a normalizable threshold eigenvector.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

namespace UV.RigidFinish

variable {X F : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem Exponentials.inner_mixed (A : Exponentials μ F) (f v g : Lp ℝ 2 μ) :
    ⟪A.E g, A.create f v⟫ = ⟪g,v⟫ * ⟪A.E g,A.E f⟫ := by
  have hs : HasDerivAt (fun t : ℝ => f + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add f
  have h₁ := HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) (A.E g))
    ((A.derivative _).comp_hasDerivAt 0 hs)
  have h₂ := (HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) g) hs).exp
  simp only [Function.comp_def, A.gram, zero_smul, add_zero, inner_zero_left] at h₁ h₂
  rw [A.gram, mul_comm]
  exact h₁.unique h₂

theorem Exponentials.create_norm (A : Exponentials μ F) (f v : Lp ℝ 2 μ) :
    ‖A.create f v‖^2 = (‖v‖^2 + ⟪f,v⟫^2) * ‖A.E f‖^2 := by
  have hs : HasDerivAt (fun t : ℝ => f + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add f
  have he := (A.derivative _).comp_hasDerivAt 0 hs
  have h₁ := HasDerivAt.inner ℝ he (hasDerivAt_const (0:ℝ) (A.create f v))
  have h₂ := (HasDerivAt.inner ℝ hs (hasDerivAt_const (0:ℝ) v)).mul
    (HasDerivAt.inner ℝ he (hasDerivAt_const (0:ℝ) (A.E f)))
  simp only [Function.comp_def, zero_smul, add_zero, inner_zero_right, zero_add,
    A.inner_mixed f v] at h₁ h₂
  have h := h₁.unique h₂
  rw [← real_inner_self_eq_norm_sq, h, real_inner_comm (A.E f) (A.create f v),
    A.inner_create, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

variable {m : Modes μ} {b : ℝ}

def Modes.variance (m : Modes μ) (t : ℝ) : ℝ := ∫ x, m.speed t x ^ 2 ∂μ

theorem Modes.variance_norm (m : Modes μ) {t : ℝ} (ht : 0 ≤ t) :
    m.variance t = ‖m.velocity ht‖ ^ 2 := by
  rw [Modes.variance, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.velocity_ae ht] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem Modes.variance_tends_zero (m : Modes μ) : Tendsto m.variance atTop (𝓝 0) := by
  have h : Tendsto m.variance atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    unfold Modes.variance
    apply tendsto_integral_filter_of_dominated_convergence (fun x => m.g x ^ 2)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (m.speed_mem ht).aestronglyMeasurable.pow 2
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards [m.pos] with x hx
      rw [norm_pow]
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (m.speed_bound ht hx) 2
    · exact (memLp_two_iff_integrable_sq m.source.aestronglyMeasurable).mp m.source
    · filter_upwards [m.pos] with x hx
      have hl := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx))
      simpa [Modes.speed, Function.comp_def] using ((hl.neg.mul_const (m.g x)).pow 2)
  simpa using h

namespace Charged

variable (A : Charged m b F)

/-- Approximate point spectrum in real energy units, defined using actual
unit vectors on the operator domain. -/
def approximateSpectrum : Set ℝ :=
  {z | ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ A.domain, ‖ψ‖ = 1 ∧ ‖A.H ψ - z • ψ‖ < ε}

theorem residual_sq {t : ℝ} (ht : 0 ≤ t) :
    let ψ := A.E (m.label t)
    ‖A.H ψ - (b-m.energy) • ψ‖^2 =
      (m.variance t + m.rate (2*t)^2) * ‖ψ‖^2 := by
  intro ψ
  have h : A.H ψ - (b-m.energy) • ψ =
      m.rate t • ψ - A.create (m.label t) (m.velocity ht) := by
    unfold ψ
    rw [(A.action_label ht).2, m.rate_eq ht]
    module
  rw [h, norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    A.toExponentials.create_norm, m.variance_norm ht, ← m.label_pair ht]
  unfold ψ
  rw [A.toExponentials.inner_create]
  ring

theorem threshold_approximate (hH : A.Homogeneous) :
    b-m.energy ∈ A.approximateSpectrum := by
  intro ε hε
  have hl := m.variance_tends_zero.add
    ((m.rate_tends_zero.comp (tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num))).pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Function.comp_def, id_eq] at hl
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hl.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  let ψ := A.E (m.label t)
  have hp : 0 < ‖ψ‖ := by
    have hh : 0 < ‖ψ‖^2 := by
      rw [← real_inner_self_eq_norm_sq, A.gram]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h] at hh; norm_num at hh)
  obtain ⟨hd, ho⟩ := hH ψ (A.action_label ht).1 ‖ψ‖⁻¹
  refine ⟨_, hd, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [ho, smul_comm (b-m.energy), ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [mul_pow, inv_pow, A.residual_sq ht]
    change (‖ψ‖^2)⁻¹ * ((m.variance t + m.rate (2*t)^2) * ‖ψ‖^2) < _
    rw [mul_comm (_ + _), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact hsmall

theorem spectral_bottom (hH : A.Homogeneous) (hf : A.HasBoseForm) :
    IsLeast A.approximateSpectrum (b-m.energy) := by
  refine ⟨A.threshold_approximate hH, ?_⟩
  intro z hz
  by_contra! hn
  obtain ⟨ψ,hd,hu,hr⟩ := hz _ (sub_pos.mpr hn)
  have hl := A.lower_bound hf hd
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm ψ (A.H ψ - z • ψ))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hh
  rw [hu] at hl
  linarith

end Charged
end UV.RigidFinish
