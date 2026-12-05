import UV.RevisionJointHeatTail
import UV.ContinuationSectorPlane
import Mathlib.Probability.Moments.Variance

/-! Concentration and ultraviolet rates for the positive-depth selector on a
fixed copy. The selector coefficients scale together; the spectral argument
is independent of that scale. -/

noncomputable section

namespace UV.SelectorDepth

open UV.RevisionJointHeat Filter MeasureTheory ProbabilityTheory Set Real Asymptotics
open scoped Topology NNReal ENNReal

private theorem positive_depth (A B v : ℝ) :
    ∀ᵐ r ∂selectorLaw A B v, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem bessel_order_ratio (v u : ℝ) :
    Tendsto (fun z => modifiedBesselK (v + u) z / modifiedBesselK v z) atTop (𝓝 1) := by
  have h := (besselK_scaled_tendsto (v + u)).div (besselK_scaled_tendsto v)
    (sqrt_pos.mpr pi_pos).ne'
  rw [div_self (sqrt_pos.mpr pi_pos).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact mul_div_mul_left _ _ (mul_pos (sqrt_pos.mpr (by positivity)) (exp_pos z)).ne'

/-- Every real selector moment converges to the corresponding moment of
the preferred depth when both selector coefficients scale together. -/
theorem moment_concentration {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v u : ℝ) :
    Tendsto (fun t : ℝ => ∫ r, r ^ u ∂selectorLaw (t*A) (t*B) v) atTop
      (𝓝 ((B/A) ^ (u/2))) := by
  have hp : 0 < 2 * sqrt (A*B) := by positivity
  have ht := (bessel_order_ratio v u).comp (Tendsto.const_mul_atTop hp tendsto_id)
  have H := ht.const_mul ((B/A) ^ (u/2))
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [selectorLaw_moment_bessel (mul_pos ht hA) (mul_pos ht hB),
    mul_div_mul_left _ _ ht.ne',
    show t * A * (t * B) = t^2 * (A*B) by ring, sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
  simp only [Function.comp_apply, id_eq]
  rw [show 2 * (t * sqrt (A * B)) = 2 * sqrt (A * B) * t by ring]

private theorem centered_square_formula {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    Integrable (fun r => (r-c)^2) (selectorLaw A B v) ∧
    (∫ r, (r-c)^2 ∂selectorLaw A B v) =
      (∫ r, r ^ (2:ℝ) ∂selectorLaw A B v) - 2*c*(∫ r, r ^ (1:ℝ) ∂selectorLaw A B v) + c^2 := by
  letI := selectorLaw_probability hA hB v
  have h₂ := (selectorLaw_moment_Z hA hB v 2).1
  have h₁ := (selectorLaw_moment_Z hA hB v 1).1
  have he (r : ℝ) : (r-c)^2 = (r^(2:ℝ) - 2*c*r^(1:ℝ)) + c^2 := by
    simp only [rpow_two, rpow_one]; ring
  have h := h₂.sub (h₁.const_mul (2*c))
  constructor
  · simpa only [he] using h.add (integrable_const (c^2))
  · simp_rw [he]
    rw [integral_add (f := fun r : ℝ => r^(2:ℝ) - 2*c*r^(1:ℝ)) h (integrable_const _),
      integral_sub h₂ (h₁.const_mul _), integral_const_mul, integral_const]
    simp

/-- The selector converges to the unique preferred depth in mean square. -/
theorem mean_square_concentration {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    Tendsto (fun t : ℝ => ∫ r, (r - sqrt (B/A))^2 ∂selectorLaw (t*A) (t*B) v)
      atTop (𝓝 0) := by
  have H := ((moment_concentration hA hB v 2).sub
    ((moment_concentration hA hB v 1).const_mul (2*sqrt (B/A)))).add_const ((sqrt (B/A))^2)
  have hb : 0 < B/A := div_pos hB hA
  rw [show (2:ℝ)/2 = 1 by norm_num, rpow_one, ← sqrt_eq_rpow] at H
  have he : B/A - 2 * sqrt (B/A) * sqrt (B/A) + sqrt (B/A) ^ 2 = 0 := by
    nlinarith [sq_sqrt hb.le]
  rw [he] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (centered_square_formula (c := sqrt (B/A)) (mul_pos ht hA) (mul_pos ht hB) v).2.symm

/-- The average uses one selector draw for the entire product of uncut
internal transfer factors, with a separately routed signed carrier and
unit vector in each Euclidean squared momentum. -/
theorem joint_line_transform {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : SectorPlane.Plane E) (S : Finset ι) (M k : ι → ℝ) (p : ι → SectorPlane.Spatial)
    (A B v : ℝ) :
    (∫ r, ∏ j ∈ S, kernel (2*r) (M j) (‖k j • (d.Ghat : E)‖^2 + ‖p j‖^2)
      ∂selectorLaw A B v) =
      selectorTransform A B v (2*∑ j ∈ S, depthProfile (M j) ((k j)^2 + ‖p j‖^2)) := by
  unfold selectorTransform kernel
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  simp only [norm_smul,d.Ghat.property,mul_one,Real.norm_eq_abs,sq_abs,← Real.exp_sum,
    ← Finset.mul_sum]
  congr 1
  ring


private theorem stretched_log_rate {F : ℝ → ℝ} {C b p s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (h : F ~[atTop] (fun x => C * x^p * exp (-b*x^s))) :
    Tendsto (fun x => -log (F x) / x^s) atTop (𝓝 b) := by
  let G (x : ℝ) := C * x^p * exp (-b*x^s)
  have hg : ∀ᶠ x in atTop, G x ≠ 0 := (eventually_gt_atTop (0:ℝ)).mono fun x hx =>
    (mul_pos (mul_pos hC (rpow_pos_of_pos hx _)) (exp_pos _)).ne'
  have hq : Tendsto (fun x => F x / G x) atTop (𝓝 1) := (isEquivalent_iff_tendsto_one hg).mp h
  have hlog : Tendsto (fun x => log (F x / G x)) atTop (𝓝 0) := by
    simpa only [log_one, Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp hq
  have h₁ := (hlog.add_const (log C)).div_atTop (tendsto_rpow_atTop hs)
  have h₂ := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero.const_mul p
  have H := (h₁.add h₂).neg.add_const b
  simp only [mul_zero, zero_add, neg_zero, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hq.eventually_ne zero_ne_one.symm] with x hx hratio
  have hF : F x ≠ 0 := fun h0 => hratio (by simp [h0])
  have hP := rpow_pos_of_pos hx p
  have hS := rpow_pos_of_pos hx s
  dsimp only [G, Pi.div_apply] at *
  rw [log_div hF (mul_pos (mul_pos hC hP) (exp_pos _)).ne',
    log_mul (mul_pos hC hP).ne' (exp_pos _).ne', log_mul hC.ne' hP.ne', log_rpow hx, log_exp]
  field_simp [hS.ne']
  ring

private theorem tail_constant_positive {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    0 < selectorTailConstant A B v :=
  div_pos (mul_pos (sqrt_pos.mpr pi_pos) (rpow_pos_of_pos hB _)) (selectorZ_pos hA hB v)

/-- The marginal internal ultraviolet rate measured against the fourth
root of the squared Euclidean momentum, with its full leading constant. -/
theorem internal_log_rate {A B M : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : 0 ≤ M) (v : ℝ) :
    Tendsto (fun x : ℝ => -log (selectorTransform A B v (2*depthProfile M x)) / x^(1/4:ℝ))
      atTop (𝓝 (2*sqrt (2*B))) := by
  exact stretched_log_rate (mul_pos (tail_constant_positive hA hB v) (rpow_pos_of_pos two_pos _))
    (by norm_num) (by simpa only [neg_mul] using selectorInternal_asymptotic hA hB hM v)

/-- At every finite positive scaling of the selector, the Laplace
multiplier has zero linear exponential rate at large spectral parameter. -/
theorem transform_linear_rate {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    Tendsto (fun ω : ℝ => -log (selectorTransform A B v ω) / ω) atTop (𝓝 0) := by
  let F (x : ℝ) := selectorTransform A B v (x-A)
  have h : F ~[atTop] fun x => selectorTailConstant A B v * x^(-v/2-1/4) *
      exp (-(2*sqrt B) * x^(1/2:ℝ)) := by
    have ht : Tendsto (fun x : ℝ => x-A) atTop atTop := tendsto_atTop_add_const_right atTop (-A) tendsto_id
    convert (selectorTransform_asymptotic hA hB v).comp_tendsto ht using 1
    ext x
    simp only [Function.comp_apply, sqrt_mul hB.le, ← sqrt_eq_rpow]
    congr 2 <;> ring
  have hy := stretched_log_rate (tail_constant_positive hA hB v) (by norm_num) h
  have hz : Tendsto (fun x : ℝ => -log (F x) / x) atTop (𝓝 0) := by
    have hprod := hy.mul (tendsto_rpow_neg_atTop (show 0 < (1/2:ℝ) by norm_num))
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [rpow_neg hx.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← rpow_add hx,
      show (1/2:ℝ)+1/2 = 1 by norm_num, rpow_one, div_eq_mul_inv]
  have hscale : Tendsto (fun x : ℝ => (A+x)/x) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := A)).div_atTop tendsto_id |>.add_const 1
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx.ne']
  have H := (hz.comp (tendsto_atTop_add_const_left atTop A tendsto_id)).mul hscale
  rw [zero_mul] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [F]
  rw [add_sub_cancel_left]
  have hxA : A+x ≠ 0 := (add_pos hA hx).ne'
  field_simp [hxA, hx.ne']


private theorem observable_bound {A B c L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hL : 0 ≤ L) (v : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hlip : ∀ r, 0 ≤ r → |f r - f c| ≤ L * |r-c|) :
    |(∫ r, f r ∂selectorLaw A B v) - f c| ≤
      L * sqrt (∫ r, (r-c)^2 ∂selectorLaw A B v) := by
  let μ := selectorLaw A B v
  letI : IsProbabilityMeasure μ := selectorLaw_probability hA hB v
  have hi := (centered_square_formula (c := c) hA hB v).1
  have hmem : MemLp (fun r => |r-c|) 2 μ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simpa only [sq_abs] using hi
  have hI := hmem.integrable (by norm_num)
  have hd : Integrable (fun r => f r - f c) μ :=
    (hI.const_mul L).mono' (hf.sub_const _).aestronglyMeasurable <|
      (positive_depth A B v).mono fun r hr => hlip r hr.le
  have hfi : Integrable f μ := by
    apply (hd.add (integrable_const (f c))).congr
    exact Eventually.of_forall fun r => sub_add_cancel (f r) (f c)
  have he : (∫ r, f r - f c ∂μ) = (∫ r, f r ∂μ) - f c := by
    rw [integral_sub hfi (integrable_const _), integral_const]
    simp
  have hs : (∫ r, |r-c| ∂μ)^2 ≤ ∫ r, (r-c)^2 ∂μ := by
    have h := variance_nonneg (fun r => |r-c|) μ
    rw [variance_eq_sub hmem] at h
    simpa only [Pi.pow_apply,sq_abs, sub_nonneg] using h
  calc
    _ = |∫ r, f r - f c ∂μ| := congrArg abs he.symm
    _ ≤ ∫ r, |f r - f c| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ r, L * |r-c| ∂μ := integral_mono_ae hd.abs (hI.const_mul L)
      ((positive_depth A B v).mono fun r hr => hlip r hr.le)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hs) hL

/-- Convergence against any measurable observable which is Lipschitz at
the preferred depth on the positive ray. -/
theorem observable_concentration {A B L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hL : 0 ≤ L) (v : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hlip : ∀ r, 0 ≤ r → |f r - f (sqrt (B/A))| ≤ L * |r - sqrt (B/A)|) :
    Tendsto (fun t : ℝ => ∫ r, f r ∂selectorLaw (t*A) (t*B) v) atTop (𝓝 (f (sqrt (B/A)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (continuous_sqrt.continuousAt.tendsto.comp (mean_square_concentration hA hB v)).const_mul L
  simp only [sqrt_zero,mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact observable_bound (mul_pos ht hA) (mul_pos ht hB) hL v f hf hlip

private theorem exp_diff_neg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |exp (-x) - exp (-y)| ≤ |x-y| := by
  have h (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : exp (-a) - exp (-b) ≤ b-a := by
    have he := add_one_le_exp (a-b)
    have hp : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have eq : exp (-a) - exp (-b) = exp (-a) * (1-exp (a-b)) := by
      rw [mul_sub, ← exp_add, show -a + (a-b) = -b by ring, mul_one]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-exp (a-b) ≤ b-a) (exp_pos _).le).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hab) hp)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hxy))), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact h x y hx hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hyx))), neg_sub, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y x hy hyx

/-- At each fixed nonnegative spectral value the normalized multiplier
converges to the fixed-depth multiplier. -/
theorem transform_concentration {A B ω : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hω : 0 ≤ ω) (v : ℝ) :
    Tendsto (fun t : ℝ => selectorTransform (t*A) (t*B) v ω) atTop
      (𝓝 (exp (-ω * sqrt (B/A)))) := by
  apply observable_concentration hA hB hω v (fun r => exp (-ω*r)) (by fun_prop)
  intro r hr
  simpa only [neg_mul, ← mul_sub, abs_mul, abs_of_nonneg hω] using
    exp_diff_neg (mul_nonneg hω hr) (mul_nonneg hω (sqrt_nonneg (B/A)))

/-- At each positive spectral value, concentration gives rate r₀; at
every finite positive concentration scale the ultraviolet linear rate is zero. -/
theorem rate_order_of_limits {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v : ℝ) :
    (∀ ω : ℝ, 0 < ω → Tendsto (fun t : ℝ =>
      -log (selectorTransform (t*A) (t*B) v ω) / ω) atTop (𝓝 (sqrt (B/A)))) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun ω : ℝ =>
      -log (selectorTransform (t*A) (t*B) v ω) / ω) atTop (𝓝 0)) ∧
    0 < sqrt (B/A) := by
  refine ⟨?_, fun t ht => transform_linear_rate (mul_pos ht hA) (mul_pos ht hB) v,
    sqrt_pos.mpr (div_pos hB hA)⟩
  intro ω hω
  have ht := (continuousAt_log (exp_pos _).ne').tendsto.comp (transform_concentration hA hB hω.le v)
  simpa only [Function.comp_apply, log_exp, neg_mul, neg_neg, mul_div_cancel_left₀ _ hω.ne'] using
    ht.neg.div_const ω


/-- At any two equal positive spectral arguments, averaging each internal
line separately gives a strictly smaller value than using one shared draw
from the selector. The difference is the variance of the per-line transfer. -/
theorem shared_transform_strict {A B ω : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hω : 0 < ω) (v : ℝ) :
    selectorTransform A B v ω ^ 2 < selectorTransform A B v (2*ω) := by
  let μ := selectorLaw A B v
  let f (r : ℝ) := exp (-ω*r)
  letI : IsProbabilityMeasure μ := selectorLaw_probability hA hB v
  letI : NoAtoms μ := by unfold μ selectorLaw; infer_instance
  have hm : MemLp f 2 μ := by
    apply MemLp.of_bound (by unfold f; fun_prop) 1
    filter_upwards [positive_depth A B v] with r hr
    exact (Real.norm_of_nonneg (exp_nonneg _)).trans_le (exp_le_one_iff.mpr (by nlinarith))
  have hinj : Function.Injective f := fun _ _ h =>
    mul_left_cancel₀ (neg_ne_zero.mpr hω.ne') (exp_injective h)
  have hp : 0 < variance f μ := by
    apply lt_of_le_of_ne (variance_nonneg _ _)
    intro he
    have hz : evariance f μ = 0 := by rw [← ofReal_variance hm, ← he]; simp
    have hc := (evariance_eq_zero_iff hm.aemeasurable).mp hz
    obtain ⟨r, hr⟩ := hc.exists
    have hne : ∀ᵐ s ∂μ, s ≠ r := by rw [ae_iff]; simp
    obtain ⟨s,hs,hbad⟩ := (hc.and hne).exists
    exact hbad (hinj (hs.trans hr.symm))
  rw [variance_eq_sub hm] at hp
  have he (r : ℝ) : (f ^ 2) r = exp (-(2*ω)*r) := by
    dsimp [f]
    rw [pow_two, ← exp_add]
    congr 1
    ring
  simp_rw [he] at hp
  exact sub_pos.mp hp

end UV.SelectorDepth
