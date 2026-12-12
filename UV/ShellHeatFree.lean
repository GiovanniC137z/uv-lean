import UV.ShellHeatFloor

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

def free (t : ℝ) (x z : V n) := G n t (‖z-x‖^2)/massG n
def wave (k y : V n) := Complex.exp (Complex.I*⟪k,y⟫)

theorem wave_norm (k y : V n) : ‖wave k y‖ = 1 := by simp [wave,Complex.norm_exp]

theorem free_mass (x : V n) (ht : 0 < T) : (∫ z, free T x z) = 1 := by
  have hi := gaussian_rescale (sqrt_pos.mpr ht) (fun _ => 1) x
  simp only [sq_sqrt ht.le,one_mul,base_integral] at hi
  unfold free
  rw [integral_div,hi,div_self (by unfold massG; positivity)]

theorem free_pos (x y : V n) (ht : 0 < T) : 0 ≤ free T x y := by
  unfold free G massG; positivity

theorem free_int (x : V n) (ht : 0 < T) : Integrable (free T x) := by
  by_contra h
  exact one_ne_zero ((free_mass x ht).symm.trans (integral_undef h))

theorem free_fourier (x k : V n) (ht : 0 < T) :
    (∫ z, (free T x z:ℂ)*wave k (z-x)) = (exp (-T*‖k‖^2):ℂ) := by
  let b := (4*T)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have aux (l : V n) : (∫ z, (free T x z:ℂ)*wave l (z-x)) =
      (((T^(-N n)/massG n:ℝ):ℂ) * ((π:ℂ)/b)^((Module.finrank ℝ (V n):ℂ)/2)) *
        Complex.exp (Complex.I^2*(‖l‖:ℂ)^2 / (4*(b:ℂ))) := by
    let φ (z : V n) := Complex.exp (-(b:ℂ)*‖z‖^2 + Complex.I*⟪l,z⟫)
    have he : (fun z => (free T x z:ℂ)*wave l (z-x)) =
        fun z => ((T^(-N n)/massG n:ℝ):ℂ) * φ (z-x) := by
      funext z
      unfold free G wave φ
      rw [show -(‖z-x‖^2)/(4*T) = -b*‖z-x‖^2 by unfold b; ring,Complex.exp_add]
      simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,
        Complex.ofReal_pow]
      ring
    rw [he,integral_const_mul,integral_sub_right_eq_self φ]
    unfold φ
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (by simpa using hb : 0 < (b:ℂ).re),mul_assoc]
  have h0 := aux 0
  simp only [wave,inner_zero_left,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
    integral_complex_ofReal,free_mass x ht,Complex.ofReal_one,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_div] at h0
  rw [aux,← h0,one_mul,Complex.I_sq,Complex.ofReal_exp]
  congr 1
  unfold b
  push_cast
  field_simp

def retained (t : ℝ) (x : V n) := ∫ z, free t x z ∂μ n

theorem retained_limit (hx : ‖x‖ < 1) : Tendsto (fun t => retained t x) (𝓝[>] 0) (𝓝 1) := by
  let f := (B n).indicator (fun _ => (1:ℝ))
  have fm : Measurable f := measurable_const.indicator measurableSet_closedBall
  have hl : Tendsto (fun t : ℝ => ∫ z, f (x+√t • z)*base z) (𝓝[>] 0)
      (𝓝 (∫ z : V n, base z)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall (fun _ =>
      by unfold base; fun_prop)) (.of_forall (fun t => ?_)) (base_int n) ?_
    · filter_upwards with z
      have : 0 ≤ base z := (exp_pos _).le
      by_cases h : x+√t • z ∈ B n <;> simp [f,h,Real.norm_of_nonneg this,this]
    · filter_upwards with z
      have hc : Tendsto (fun t : ℝ => x+√t • z) (𝓝[>] 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x+√t • z) by fun_prop).continuousWithinAt
          (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [hc.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))] with t ht
      rw [show f (x+√t • z) = 1 from indicator_of_mem (ball_subset_closedBall ht) _,one_mul]
  rw [base_integral] at hl
  have hn : massG n ≠ 0 := by unfold massG; positivity
  have hh := hl.div_const (massG n)
  rw [div_self hn] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [← gaussian_rescale (sqrt_pos.mpr ht) f x,sq_sqrt ht.le,retained,μ]
  simp only [free,integral_div]
  rw [← integral_indicator (show MeasurableSet (B n) from measurableSet_closedBall)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ B n <;> simp [f,hz]

end UV.ShellHeat
