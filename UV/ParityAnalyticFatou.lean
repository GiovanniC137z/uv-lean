import UV.ParityAnalyticAverage

/-! A vertical boundary theorem for the imaginary part of every
analytic symbol in a horizontal strip. The result is a true limit
almost everywhere, with its exact Poisson extension in the interior. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped NNReal
variable {C : ℝ≥0} {A : ℝ → ℝ} {x : ℝ}

theorem zoom {b : ℝ} (hb : HasDerivAt A b x) (t : ℝ) :
    Tendsto (fun y => increment A x y t) (𝓝[>] (0:ℝ)) (𝓝 (b*t)) := by
  have he : HasDerivAt (fun y => x+y*t) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const t).const_add x
  have hh : HasDerivAt (fun y => A (x+y*t)) (b*t) 0 := by
    have hd : HasDerivAt A b (x+(0:ℝ)*t) := by simpa using hb
    exact hd.comp 0 he
  simpa only [increment,zero_add,zero_mul,add_zero,smul_eq_mul,div_eq_mul_inv,
    mul_comm ( _ : ℝ)⁻¹] using hh.tendsto_slope_zero_right

theorem tangent_kernel (b : ℝ) :
    (∫ t,rate t*(b*t))= -(Real.pi*b) := by
  have h := primitive_kernel (g:=fun _ => b) (B:=fun t => b*t) (abs_nonneg b)
    continuous_const (fun _ => le_rfl) (fun t => (abs_mul _ _).le)
    (fun t => by simpa using (hasDerivAt_id' t).const_mul b)
  rw [integral_mul_const,cauchy_mass] at h
  exact neg_eq_iff_eq_neg.mp h.symm

variable {F : ℂ → ℂ} (hf : UpperAnalytic F) (hb : InStrip F C)
theorem vertical (ha : LipschitzWith C A)
    (hm : ∀ x : ℝ,∀ y>0,(∫ t,rate t * increment A x y t)= -(Real.pi*AtHeight F x y))
    (hd : DifferentiableAt ℝ A x) :
    Tendsto (AtHeight F x) (𝓝[>] 0) (𝓝 (deriv A x)) := by
  have hl : Tendsto (fun y => ∫ t,rate t*increment A x y t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t,rate t*(deriv A x*t))) := by
    refine kernel_limit (C:=C) ?_ (.of_forall fun y => increment_cont ha.continuous x y)
      (zoom hd.hasDerivAt)
    exact (eventually_mem_nhdsWithin).mono (fun y hy => increment_bound ha x hy)
  rw [tangent_kernel] at hl
  have he := hl.neg.div_const Real.pi
  rw [neg_neg,mul_div_cancel_left₀ _ Real.pi_pos.ne'] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hm x y hy,neg_neg,mul_div_cancel_left₀ _ Real.pi_pos.ne']

include hf hb in
theorem boundary :
    ∃ A : ℝ → ℝ,LipschitzWith C A ∧
      ∀ᵐ x : ℝ,Tendsto (AtHeight F x) (𝓝[>] 0) (𝓝 (deriv A x)) := by
  obtain ⟨φ,A,hp,hA,ha⟩ := horizontal_subseq hf hb
  refine ⟨A,hA,?_⟩
  filter_upwards [hA.ae_differentiableAt (μ:=volume)] with x hx
  exact vertical hA (fun x _ hy => primitive_average hf hb hp ha x hy) hx

end UV.ParityFinish
