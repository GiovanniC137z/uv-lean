import UV.ChargedWeightedHeat

/-! The weighted long-collar estimate. Factor the heat after a fixed positive
time, so multiplication by sqrt F only occurs on the regularized range. -/
noncomputable section

open MeasureTheory Real Set Filter UV.CollarEigenmode UV.ResumeCollarSpectral
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2)
open scoped InnerProductSpace ENNReal Topology

namespace UV.ChargedBridge
variable {J : AngularCharge} (b : ChargedBasis J)
  (B : HilbertBasis b.index ℂ RadialL2)

private theorem coefficient_bound {u v : RadialL2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖B.repr u i‖ ≤ c * ‖B.repr v i‖) :
    ‖u‖ ≤ c * ‖v‖ := by
  have hsum (x : RadialL2) : HasSum (fun i => ‖B.repr x i‖^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (B.repr x)
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hsum u) ((hsum v).mul_left (c^2))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (mul_pow _ _ _)

/-- P₀ is the entire ground projection in the charged eigenbasis. The
bound allows degenerate ground spaces. -/
theorem decaying_complement {E₀ E₁ z : ℝ} (hz : 0 < z)
    (gap : ∀ i, b.energy i = E₀ ∨ E₁ ≤ b.energy i)
    (P T : RadialL2 →L[ℂ] RadialL2)
    (hP : ∀ x i, B.repr (P x) i = if b.energy i = E₀ then B.repr x i else 0)
    (hT : ∀ x i, B.repr (T x) i = (exp (-z*b.energy i) : ℂ)*B.repr x i) :
    ‖T.comp (1-P)‖ ≤ exp (-z*E₁) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun x =>
    coefficient_bound b B (exp_pos _).le fun i => ?_
  rw [ContinuousLinearMap.comp_apply, hT,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,hP]
  rcases gap i with e|e
  · simp [e]
    positivity
  · split
    · simp
      positivity
    rw [sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hz.le))) (norm_nonneg _)

/-- Construct both weighted heat maps on the full radial L² space.
The time-t statement includes the exact two exponential factors. -/
theorem charged_long_collar (hB : ∀ i, B i = radialComplexLift (b.basis i))
    {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) (hm : Measurable F) (hF : ∀ r, 0 ≤ F r)
    (hub : ∀ r ∈ Ioc 0 1, F r ≤ exp (logWeight a r))
    {E₀ E₁ : ℝ} (hgap : E₀ < E₁) (gap : ∀ i, b.energy i = E₀ ∨ E₁ ≤ b.energy i)
    (P : RadialL2 →L[ℂ] RadialL2)
    (hP : ∀ x i, B.repr (P x) i = if b.energy i = E₀ then B.repr x i else 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ T₀ A₀ : RadialL2 →L[ℂ] RadialL2,
      (∀ x i, B.repr (T₀ x) i = (exp (-t₀*b.energy i) : ℂ)*B.repr x i) ∧
      (∀ x, ∀ᵐ r ∂radialMeasure, A₀ x r = (sqrt (F r) : ℂ)*T₀ x r) ∧
      Tendsto (fun t => exp (t₀*E₀)*‖A₀‖*exp (-(t-t₀)*(E₁-E₀))) atTop (𝓝 0) ∧
      ∀ t, t₀ < t → ∃ T A : RadialL2 →L[ℂ] RadialL2,
      (∀ x i, B.repr (T x) i = (exp (-t*b.energy i) : ℂ)*B.repr x i) ∧
      (∀ x, ∀ᵐ r ∂radialMeasure, A x r = (sqrt (F r) : ℂ)*T x r) ∧
      ‖(exp (t*E₀) : ℂ) • A.comp (1-P)‖ ≤ exp (t₀*E₀)*‖A₀‖*exp (-(t-t₀)*(E₁-E₀)) := by
  obtain ⟨T₀,A₀,tact,_,aw,_⟩ := charged_weighted_heat J b B hB ha F hm hF hub ht₀
  refine ⟨T₀,A₀,tact,aw,?_,fun t ht => ?_⟩
  · have ht : Tendsto (fun t : ℝ => (t-t₀)*(E₁-E₀)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-t₀) tendsto_id).atTop_mul_const (sub_pos.mpr hgap)
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (exp (t₀*E₀)*‖A₀‖)
  obtain ⟨S,_,hs,_⟩ := charged_spectral_heat J b B (sub_pos.mpr ht)
  refine ⟨T₀.comp S,A₀.comp S,fun x i => ?_,fun x => aw (S x),?_⟩
  · rw [ContinuousLinearMap.comp_apply,tact,hs,← mul_assoc,← Complex.ofReal_mul,← exp_add]
    ring_nf
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,ContinuousLinearMap.comp_assoc]
  calc
    _ ≤ exp (t*E₀) * (‖A₀‖ * exp (-(t-t₀)*E₁)) := mul_le_mul_of_nonneg_left
      ((A₀.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        (decaying_complement b B (sub_pos.mpr ht) gap P S hP hs) (norm_nonneg _))) (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, mul_right_comm (exp (t₀*E₀)), ← exp_add, ← exp_add]
      ring_nf

end UV.ChargedBridge
