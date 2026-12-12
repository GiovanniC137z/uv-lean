import UV.PairPlaneAsymptotic

/-! The signed spectral data are written in density form dρ_S = a dρ_V.
The density may grow as √s. No integrated positive moment is required. -/

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Metric Real Filter
open scoped Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} {x : ℝ}

def kernel (μ : Measure ℝ) (a : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  ∫ s, a s/(x+s)^(j+1) ∂μ

theorem point_bound {s : ℝ} (hs : 0 ≤ s) (ha : |a s| ≤ 1+√s)
    (j : ℕ) (hx : 0 < x) :
    ‖a s/(x+s)^(j+1)‖ ≤ (2/x+1)/x^j := by
  have h : |a s| ≤ (2/x+1)*(x+s) := by
    apply ha.trans
    have h1 := sq_nonneg (√s-1)
    have h2 : 2/x*x = 2 := div_mul_cancel₀ _ hx.ne'
    have h3 : 0 ≤ 2/x*s := by positivity
    nlinarith [sq_sqrt hs,sqrt_nonneg s]
  rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),pow_succ]
  calc
    _ ≤ (2/x+1)*(x+s)/((x+s)^j*(x+s)) := by gcongr
    _ = (2/x+1)/(x+s)^j := by field_simp
    _ ≤ _ := by gcongr; linarith

theorem kernel_int (h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s)
    (ma : Measurable a) (j : ℕ) (hx : 0 < x) :
    Integrable (fun s => a s/(x+s)^(j+1)) μ := by
  apply (integrable_const ((2/x+1)/x^j)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [h] with s hs
  exact point_bound hs.1 hs.2 j hx

theorem kernel_deriv (h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s)
    (ma : Measurable a) (n : ℕ) (hx : 0 < x) :
    HasDerivAt (kernel μ a n) (-((n:ℝ)+1)*kernel μ a (n+1) x) x := by
  let f (y v : ℝ) := a v/(y+v)^(n+1)
  let g (y v : ℝ) := -((n:ℝ)+1)*(a v/(y+v)^(n+2))
  have hl (y : ℝ) (hy : y ∈ ball x (x/2)) : x/2 ≤ y := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hy
    linarith
  have hi := ((kernel_int h ma (n+1) (half_pos hx)).norm).const_mul ((n:ℝ)+1)
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) μ :=
    .of_forall (fun _ => by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
  have hg : AEStronglyMeasurable (g x) μ := by
    apply Measurable.aestronglyMeasurable; unfold g; fun_prop
  have hd : HasDerivAt (fun y => ∫ v, f y v ∂μ) (∫ v, g x v ∂μ) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (half_pos hx)
      hm (kernel_int h ma _ hx) hg ?_ hi ?_).2
    · filter_upwards [h] with v hv
      intro y hy
      have hv' := hv.1
      have hy' := (half_pos hx).trans_le (hl y hy)
      unfold g
      rw [norm_mul,norm_neg,Real.norm_of_nonneg (by positivity),norm_div,
        Real.norm_of_nonneg (show 0 ≤ (y+v)^(n+2) by positivity),norm_div,Real.norm_of_nonneg (show 0 ≤ (x/2+v)^(n+1+1) by positivity)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (hl y hy) v) _)) (by positivity)
    filter_upwards [h] with v hv
    intro y hy
    have hv' := hv.1
    have hy' := (half_pos hx).trans_le (hl y hy)
    have D := (hasDerivAt_const y (a v)).div
      (((hasDerivAt_id' y).add_const v).pow (n+1))
      (by change (y+v)^(n+1) ≠ 0; positivity)
    unfold f g
    convert D using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring
  unfold g at hd
  rw [integral_const_mul] at hd
  exact hd

theorem spectral_jet (h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s)
    (ma : Measurable a) (j : ℕ) (hx : 0 < x) :
    iteratedDeriv j (kernel μ a 0) x = (-1:ℝ)^j * j.factorial * kernel μ a j x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have H := (kernel_deriv h ma j hx).const_mul ((-1:ℝ)^j * j.factorial)
    have hh : iteratedDeriv j (kernel μ a 0) =ᶠ[𝓝 x]
        fun y => (-1:ℝ)^j * j.factorial * kernel μ a j y := by
      filter_upwards [lt_mem_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ,(H.congr_of_eventuallyEq hh).deriv,Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem ratio (s : ℝ) : Tendsto (fun x => x/(x+s)) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul s).const_add 1
  simp only [mul_zero,add_zero] at h
  have hi := h.inv₀ one_ne_zero
  rw [inv_one] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [show 1+s*y⁻¹ = (y+s)/y by field_simp,inv_div]


theorem vector_limit (hs : ∀ᵐ s ∂μ, 0 ≤ s) (j : ℕ) :
    Tendsto (fun x => x^(j+1)*iteratedDeriv j (kernel μ (fun _ => 1) 0) x) atTop
      (𝓝 ((-1:ℝ)^j*j.factorial*μ.real univ)) := by
  have h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |(1:ℝ)| ≤ 1+√s := by
    filter_upwards [hs] with s h using ⟨h, by simp⟩
  have t : Tendsto (fun x => ∫ s, (x/(x+s))^(j+1) ∂μ) atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; fun_prop) ?_
      (integrable_const _) (.of_forall fun s => by simpa using (ratio s).pow (j+1))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  rw [integral_const,smul_eq_mul,mul_one] at t
  apply (t.const_mul ((-1:ℝ)^j*j.factorial)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [spectral_jet h measurable_const j hx,kernel,mul_left_comm (x^(j+1)),←integral_const_mul (x^(j+1))]
  simp only [div_pow,mul_one_div]

theorem scalar_limit (hs : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ √s) (ma : Measurable a) (j : ℕ) :
    Tendsto (fun x => x^j*√x*iteratedDeriv j (kernel μ a 0) x) atTop (𝓝 0) := by
  have h : ∀ᵐ s ∂μ, 0 ≤ s ∧ |a s| ≤ 1+√s := by
    filter_upwards [hs] with s h using ⟨h.1,h.2.trans (le_add_of_nonneg_left zero_le_one)⟩
  let F (x s : ℝ) := (x/(x+s))^j * (√x*a s/(x+s))
  have t : Tendsto (fun x => ∫ s, F x s ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold F; fun_prop) ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      filter_upwards [hs] with s h
      have sp := h.1
      unfold F
      rw [norm_mul,Real.norm_of_nonneg (by positivity)]
      apply mul_le_one₀ (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
        (by linarith))) (norm_nonneg _)
      rw [norm_div,norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs,
        Real.norm_of_nonneg (by linarith),div_le_one (by linarith)]
      apply (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg x)).trans
      nlinarith [sq_sqrt hx.le,sq_sqrt sp,sq_nonneg (√x-√s)]
    filter_upwards with s
    have l := ((ratio s).pow (j+1)).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).sqrt.mul_const (a s))
    simp only [sqrt_zero,zero_mul,mul_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold F
    rw [pow_succ,sqrt_inv,mul_assoc,show x/(x+s)*((√x)⁻¹*a s) = √x*a s/(x+s) by
      rw [div_eq_mul_inv,div_eq_mul_inv,← mul_assoc,mul_right_comm x, mul_assoc x,
        ←mul_assoc x,show x*(√x)⁻¹ = √x by
          rw [←div_eq_mul_inv,div_eq_iff (by positivity),←sq,sq_sqrt hx.le]]
      ring]
  rw [integral_zero] at t
  have l := t.const_mul ((-1:ℝ)^j*j.factorial)
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [spectral_jet h ma j hx,kernel,mul_left_comm (x^j*√x),←integral_const_mul (x^j*√x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  unfold F
  rw [div_pow,pow_succ,div_eq_mul_inv (a s),mul_inv_rev]
  ring

end UV.SpinorSpectral
