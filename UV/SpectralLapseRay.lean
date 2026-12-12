import Mathlib.Analysis.PSeries
import UV.SpectralLapseTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A discrete estimate on a torus ray. Past the scale (ac)^(-1/2),
a bounded primitive plus a monotone correction gives a telescoping
upper sum, including the interval that crosses the maximum. -/
noncomputable section
namespace UV.SpectralLapse
open Real MeasureTheory Set Filter
open scoped Topology

open private shift_derivative shift_lower from UV.SpectralLapseTail

private def primitive (v : ℝ) := 2*arctan (exp v)
private def rise (v : ℝ) := 1/cosh (min v 0)

private theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (1/cosh x) x := by
  have h := ((hasDerivAt_arctan (exp x)).comp x (hasDerivAt_exp x)).const_mul 2
  convert h using 1
  rw [Real.cosh_eq,exp_neg]
  have := exp_pos x
  field_simp
  ring

private theorem rise_mono : Monotone rise := by
  intro x y h
  apply one_div_le_one_div_of_le (cosh_pos _)
  rw [cosh_le_cosh,abs_of_nonpos (min_le_right ..),abs_of_nonpos (min_le_right ..)]
  exact neg_le_neg (min_le_min_right _ h)

private theorem rise_step {x y : ℝ} (h : x≤y) :
    1/cosh y - 1/cosh x ≤ rise y - rise x := by
  by_cases hx : x≤0
  · rw [rise,rise,min_eq_left hx]
    refine sub_le_sub ?_ le_rfl
    apply one_div_le_one_div_of_le (cosh_pos _)
    rw [cosh_le_cosh]
    rcases le_total y 0 with hy|hy
    · rw [min_eq_left hy]
    · rw [min_eq_right hy,abs_zero]; exact abs_nonneg _
  · refine le_trans (sub_nonpos.mpr ?_) (sub_nonneg.mpr (rise_mono h))
    apply one_div_le_one_div_of_le (cosh_pos _)
    rw [cosh_le_cosh,abs_of_pos (lt_of_not_ge hx),abs_of_pos ((lt_of_not_ge hx).trans_le h)]
    exact h

private def potential (b u : ℝ) := primitive u/b + rise u

private theorem step {b u v : ℝ} (hb : 0<b) (h : b≤v-u) :
    1/cosh v ≤ potential b v - potential b u := by
  have huv := sub_pos.mp (hb.trans_le h)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope primitive (fun t => 1/cosh t) huv
    (fun y _ => (primitive_deriv y).continuousAt.continuousWithinAt)
    (fun y _ => primitive_deriv y)
  have eq : 1/cosh x*(v-u) = primitive v-primitive u := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp he
  have lt := (mul_le_mul_of_nonneg_left h (by have := cosh_pos x; positivity : 0≤1/cosh x)).trans_eq eq
  have h1 := (le_div_iff₀ hb).mpr lt
  have h2 := rise_step hx.2.le
  have h3 := rise_mono hx.1.le
  unfold potential
  rw [sub_div] at h1
  linarith

def rayArg (a c : ℝ) (n : ℕ) := shift a (a*c*(n:ℝ)^2)

private theorem ray_step {a c : ℝ} (ha : 0<a) (hc : 0<c)
    {n : ℕ} (hn : (sqrt (a*c))⁻¹ ≤ (n:ℝ)) :
    1/cosh (rayArg a c (n+1)) ≤
    potential (sqrt (a*c)) (rayArg a c (n+1))-potential (sqrt (a*c)) (rayArg a c n) := by
  let b := sqrt (a*c)
  have hb : 0<b := by unfold b; positivity
  have hb2 : b^2=a*c := sq_sqrt (by positivity)
  have hs : 1 ≤ b*(n:ℝ) := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hb).mp hn
  have h0 : 1 ≤ a*c*(n:ℝ)^2 := by rw [←hb2,←mul_pow]; exact one_le_pow₀ hs
  let x := a*c*(n:ℝ)^2
  let y := a*c*((n+1:ℕ):ℝ)^2
  have gap : 2*b ≤ y-x := by
    unfold x y
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs hb.le,show a*c*(n:ℝ)=b*(b*n) by rw [←hb2]; ring]
  have hxy := sub_pos.mp (lt_of_lt_of_le (by positivity) gap)
  have cont : ContinuousOn (shift a) (Icc x y) := by
    unfold shift
    have pn (z) (hz : z∈Icc x y) : z/a≠0 := ne_of_gt (div_pos (zero_lt_one.trans_le (h0.trans hz.1)) ha)
    fun_prop (disch := assumption)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (shift a) (fun z => 1-1/(2*z)) hxy cont
    (fun z hz => shift_derivative ha (h0.trans_lt hz.1))
  apply step hb
  change b ≤ shift a y - shift a x
  have h1 : 1/2 ≤ (shift a y-shift a x)/(y-x) :=
    (shift_lower (h0.trans_lt hz.1)).trans_eq he
  linarith [(le_div_iff₀ (sub_pos.mpr hxy)).mp h1]

private theorem partial_ray {a c : ℝ} (ha : 0<a) (hc : 0<c) (N : ℕ) :
    (∑ i ∈ Finset.range N, 1/cosh (rayArg a c (i+1))) ≤
      2+(1+π)/sqrt (a*c) := by
  let b := sqrt (a*c)
  have hb : 0<b := by unfold b; positivity
  let M := ⌈b⁻¹⌉₊
  let f := fun i : ℕ => 1/cosh (rayArg a c (i+1))
  let g := fun i : ℕ => potential b (rayArg a c (M+i))
  have nonneg (i) : 0≤f i := by unfold f; have := cosh_pos (rayArg a c (i+1)); positivity
  have short : ∑ i ∈ Finset.range M, f i ≤ b⁻¹+1 := by
    have bound (i) (_ : i ∈ Finset.range M) : f i ≤ 1 :=
      (div_le_self zero_le_one (one_le_cosh _))
    apply (Finset.sum_le_sum bound).trans
    simpa using (Nat.ceil_lt_add_one (inv_pos.mpr hb).le).le
  have tail : ∑ i ∈ Finset.range N, f (M+i) ≤ π/b+1 := by
    have h (i) (_ : i∈Finset.range N) : f (M+i) ≤ g (i+1)-g i :=
      ray_step ha hc (n:=M+i) ((Nat.le_ceil b⁻¹).trans (Nat.cast_le.mpr (Nat.le_add_right M i)))
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_range_sub]
    have low : 0≤g 0 := by
      unfold g potential primitive rise
      exact add_nonneg (div_nonneg (mul_nonneg zero_le_two (arctan_nonneg.mpr (exp_pos _).le)) hb.le)
        (one_div_nonneg.mpr (cosh_pos _).le)
    apply (sub_le_self _ low).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (by unfold primitive; linarith [arctan_lt_pi_div_two (exp (rayArg a c (M+N)))]) hb.le)
      (div_le_self zero_le_one (one_le_cosh _))
  have inc := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show N ≤ M+N by omega)) (f:=f) (fun i _ _ => nonneg i)
  rw [Finset.sum_range_add] at inc
  apply inc.trans ((add_le_add short tail).trans_eq _)
  change b⁻¹+1+(π/b+1)=2+(1+π)/b
  ring

def raySample (a c : ℝ) (n : ℕ) := sqrt c / 2 * (1/cosh (rayArg a c (n+1)))

theorem ray_cost {a c : ℝ} (ha : 0<a) (hc : 0<c) (N : ℕ) :
    ∑ i ∈ Finset.range N, raySample a c i ≤ sqrt c + (1+π)/2*(sqrt a)⁻¹ := by
  unfold raySample
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (partial_ray ha hc N) (by positivity : 0≤sqrt c/2)).trans_eq
  rw [Real.sqrt_mul ha.le]
  field_simp

theorem sample_value {m c : ℝ} (hm : 0<m) (hc : 0<c) {τ : ℝ} (ht : 0<τ) (n : ℕ) :
    let j := ((n+1:ℕ):ℝ)
    let z := m^2*c*j^2
    z * (exp (-τ*z)/(m^2+z*exp (-2*τ*z))) / j = raySample (m^2*τ) c n := by
  intro j z
  have hj : 0<j := by unfold j; positivity
  have hz : 0<z := by unfold z; positivity
  have id : z/m^2 = c*j^2 := by unfold z; field_simp
  rw [vector_rescale hm hz τ,id,vector_cosh _ (show 0<c*j^2 by positivity)]
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq hj.le]
  unfold raySample rayArg shift
  change _ = sqrt c / 2 * (1/cosh (m^2*τ*c*j^2-1/2*log (m^2*τ*c*j^2/(m^2*τ))))
  rw [show m^2*τ*c*j^2/(m^2*τ) = c*j^2 by field_simp,
      show m^2*τ*c*j^2 = m^2*τ*(c*j^2) by ring]
  field_simp

def raySquare (m c : ℝ) (n : ℕ) := m^2*c*((n+1:ℕ):ℝ)^2

def meanVector (μ : Measure ℝ) (m z : ℝ) :=
  ∫ τ, exp (-τ*z)/(m^2+z*exp (-2*τ*z)) ∂μ

/-- Index n in Lean represents sample n+1 on the ray. The same probability
law is used at all momenta. The bound saves one square root of c compared
with the four-variation estimate in the manuscript. -/
theorem ray_half_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (support : ∀ᵐ τ ∂μ, 0<τ) {m c : ℝ} (hm : 0<m) (hc : 0<c)
    (moment : Integrable (fun τ => (sqrt (m^2*τ))⁻¹) μ) :
    let F := fun n => raySquare m c n*meanVector μ m (raySquare m c n) / ((n+1:ℕ):ℝ)
    Summable F ∧ (∑' n, F n) ≤ sqrt c+(1+π)/2*(∫ τ, (sqrt (m^2*τ))⁻¹ ∂μ) := by
  intro F
  let f := fun n τ => raySample (m^2*τ) c n
  have eq (n : ℕ) : F n = ∫ τ,f n τ ∂μ := by
    unfold F meanVector
    rw [←integral_const_mul,←integral_div]
    apply integral_congr_ae
    filter_upwards [support] with τ ht
    exact sample_value hm hc ht n
  have nn (n) (τ) : 0≤ f n τ := by
    have := cosh_pos (rayArg (m^2*τ) c (n+1))
    unfold f raySample
    positivity
  have i (n) : Integrable (f n) μ := by
    have meas : Measurable (f n) := by unfold f raySample rayArg shift; fun_prop
    apply (integrable_const (μ:=μ) (sqrt c/2)).mono' meas.aestronglyMeasurable
    refine ae_of_all _ (fun τ => ?_)
    rw [Real.norm_of_nonneg (nn n τ)]
    exact mul_le_of_le_one_right (by positivity : 0≤sqrt c/2) (div_le_self zero_le_one (one_le_cosh _))
  have bound (N : ℕ) :
      ∑ n ∈ Finset.range N, F n ≤ sqrt c+(1+π)/2*(∫ τ, (sqrt (m^2*τ))⁻¹ ∂μ) := by
    simp_rw [eq]
    have h := moment.const_mul ((1+π)/2)
    rw [←integral_finset_sum (f:=f) _ (fun n _ => i n),←integral_const_mul,
      show sqrt c = ∫ _ : ℝ,sqrt c ∂μ by simp,←integral_add (integrable_const _) h]
    apply integral_mono_ae (integrable_finset_sum _ (fun n _ => i n)) ((integrable_const _).add h)
    filter_upwards [support] with τ ht
    exact ray_cost (mul_pos (sq_pos_of_pos hm) ht) hc N
  have hs := summable_of_sum_range_le (fun n => by rw [eq]; exact integral_nonneg (nn n)) bound
  exact ⟨hs,le_of_tendsto' hs.hasSum.tendsto_sum_nat bound⟩


/-- A common unsubtracted positive spectral law would give a nondecreasing
sequence z F(z), already strictly positive at the first sample. This
contradicts the harmonic bound without any interpolation in momentum. -/
theorem ray_no_stieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (support : ∀ᵐ τ ∂μ, 0<τ) {m c : ℝ} (hm : 0<m) (hc : 0<c)
    (moment : Integrable (fun τ => (sqrt (m^2*τ))⁻¹) μ) :
    ¬∃ ν : Measure ℝ, (∀ᵐ s ∂ν, 0≤s) ∧ ∀ n,
      meanVector μ m (raySquare m c n) = ∫ s, 1/(raySquare m c n+s) ∂ν := by
  rintro ⟨ν,nn,rep⟩
  let z := raySquare m c
  have hz (n) : 0<z n := by unfold z raySquare; positivity
  have pos (n) : 0<meanVector μ m (z n) := by
    let f := fun τ : ℝ => exp (-τ*z n)/(m^2+z n*exp (-2*τ*z n))
    have hp := hz n
    have hi : Integrable f μ := by
      apply (integrable_const (μ:=μ) (1/m^2)).mono'
        (Measurable.aestronglyMeasurable (by unfold f; fun_prop))
      filter_upwards [support] with τ ht
      have hu := exp_le_one_iff.mpr (by nlinarith : -τ*z n ≤ 0)
      rw [Real.norm_of_nonneg (by unfold f; positivity : 0≤f τ)]
      exact div_le_div₀ zero_le_one hu (by positivity) (le_add_of_nonneg_right (by positivity))
    have h (τ) : 0<f τ := by unfold f; positivity
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all μ (fun τ => (h τ).le)) hi).mpr
    rw [show Function.support f=univ by ext τ; simp [Function.mem_support,(h τ).ne'],measure_univ]
    exact zero_lt_one
  have int (n) : Integrable (fun s => 1/(z n+s)) ν :=
    Integrable.of_integral_ne_zero ((rep n).symm.trans_ne (pos n).ne')
  let B := z 0 * meanVector μ m (z 0)
  have bp := mul_pos (hz 0) (pos 0)
  have lo (n) : B ≤ z n * meanVector μ m (z n) := by
    have inc : z 0 ≤ z n := by
      unfold z raySquare
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (by omega)) 2) (by positivity)
    unfold B z
    rw [rep,rep,←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae ((int 0).const_mul _) ((int n).const_mul _)
    filter_upwards [nn] with s hs
    change z 0*(1/(z 0+s)) ≤ z n*(1/(z n+s))
    have a := hz 0
    have b := hz n
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right inc hs]
  have harm : Summable (fun n : ℕ => B / ((n+1:ℕ):ℝ)) :=
    (ray_half_moment μ support hm hc moment).1.of_nonneg_of_le
      (fun _ => div_nonneg bp.le (by positivity)) (fun n => div_le_div_of_nonneg_right (lo n) (by positivity))
  have hinv : Summable (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) :=
    (summable_mul_left_iff bp.ne').mp (by simpa only [div_eq_mul_inv] using harm)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

end UV.SpectralLapse
