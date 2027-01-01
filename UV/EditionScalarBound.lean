import UV.EditionScalarRim

/-! Apply the two-lip bound with no boundary continuity assumption.
All statements use the disk coordinate of the scalar comparison. -/
noncomputable section
namespace UV.ScalarRim
open MeasureTheory Set Real Filter Metric UV.ParityFinish
open scoped Topology
local notation "w" => UV.ParityFinish.cauchy

theorem strict_mean {a : ℝ} (ha : 0<a) {R : ℝ → ℝ} (hm : Measurable R)
    (hR : ∀ s > a, R s < 1) :
    Integrable (fun t => w t * √(R (S a t))) ∧
    (∫ t, w t * √(R (S a t))) < π := by
  let f := fun t => w t * √(R (S a t))
  have h : ∀ᵐ t, f t < w t := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with t ht
    have hs : a < S a t := by unfold S; nlinarith [mul_pos ha (sq_pos_of_ne_zero ht)]
    exact mul_lt_of_lt_one_right (cauchy_pos t) ((sqrt_lt' one_pos).mpr
      (by simpa using hR _ hs))
  have hi : Integrable f := by
    refine cauchy_int.mono' ?_ ?_
    · have hw := cauchy_cont.measurable
      apply Measurable.aestronglyMeasurable
      exact hw.mul (hm.comp (show Measurable (S a) by unfold S; fun_prop)).sqrt
    · filter_upwards [h] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (cauchy_pos t).le (sqrt_nonneg _))]
      exact ht.le
  have hh : 0 < ∫ t,w t - f t := by
    apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun t ht => sub_nonneg.mpr ht.le)
      (cauchy_int.sub hi)).mpr
    apply lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) by simp)
    apply measure_mono_ae
    filter_upwards [h] with t ht using fun _ => (sub_pos.mpr ht).ne'
  rw [integral_sub cauchy_int hi,cauchy_mass] at hh
  exact ⟨hi,sub_pos.mp hh⟩

theorem bound {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ f z)
    {M : ℝ} (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M)
    {a : ℝ} (ha : 0<a) {R : ℝ → ℝ} (hm : Measurable R)
    (hR : ∀ s > a, R s < 1)
    (hrim : ∀ᵐ t : ℝ, ∃ L : ℂ,
       Tendsto (fun r => f (circleMap 0 r (angle t))) (𝓝[<] (1:ℝ)) (𝓝 L) ∧
       ‖L‖^2 ≤ R (S a t)) :
    ‖f 0‖ ≤ √a / π * (∫ s in Ioi a, √(R s) / (s * √(s-a))) ∧
      √a / π * (∫ s in Ioi a, √(R s) / (s * √(s-a))) < 1 := by
  let g (t : ℝ) := limUnder (𝓝[<] (1:ℝ)) (fun r => f (circleMap 0 r (angle t)))
  have hRim : ∀ᵐ t : ℝ,
      Tendsto (fun r => f (circleMap 0 r (angle t))) (𝓝[<] (1:ℝ)) (𝓝 (g t)) ∧
      ‖g t‖ ≤ √(R (S a t)) := by
    filter_upwards [hrim] with t ht
    obtain ⟨L,hl,he⟩ := ht
    have e : g t = L := hl.limUnder_eq
    rw [e]
    exact ⟨hl,le_sqrt_of_sq_le he⟩
  have hu : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), |r|<1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (-1:ℝ)<1))] with r hr hl using abs_lt.mpr ⟨hl,hr⟩
  have h : Tendsto (fun r => ∫ t,wave f r t) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t,(w t:ℂ)*g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => w t*M)
      (hu.mono fun _ h => (mean hf hb h).1.aestronglyMeasurable) ?_ (cauchy_int.mul_const M) ?_
    · filter_upwards [hu] with r hr
      filter_upwards with t
      rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cauchy_pos _)]
      exact mul_le_mul_of_nonneg_left (hb _ (by rw [norm_circleMap_zero];exact hr)) (cauchy_pos t).le
    · filter_upwards [hRim] with t ht using ht.1.const_mul _
  have he := tendsto_nhds_unique (tendsto_const_nhds.congr'
    (hu.mono fun _ hr => (mean hf hb hr).2.symm)) h
  obtain ⟨hi,hs⟩ := strict_mean ha hm hR
  have hn : ‖(π:ℂ)*f 0‖ ≤ ∫ t,w t * √(R (S a t)) := by
    rw [he]
    apply norm_integral_le_of_norm_le hi
    filter_upwards [hRim] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cauchy_pos _)]
    exact mul_le_mul_of_nonneg_left ht.2 (cauchy_pos t).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos] at hn
  rw [div_mul_eq_mul_div,show √a * (∫ s in Ioi a, √(R s) / (s * √(s-a))) = _
    from density ha (fun s => √(R s)) hi,le_div_iff₀ pi_pos,div_lt_iff₀ pi_pos,one_mul,mul_comm]
  exact ⟨hn,hs⟩


theorem rim_chart (a t : ℝ) :
    let z := circleMap 0 1 (angle t)
    4 * (a:ℂ) * z / (1+z)^2 = (S a t : ℂ) := by
  intro z
  have hz : 1+z ≠ 0 := circle_away t
  unfold S
  push_cast
  rw [←cay_circle t]
  change _ = (a:ℂ) * (1+cay z ^ 2)
  rw [cay,div_pow,mul_pow,Complex.I_sq]
  field_simp
  ring

theorem probability {a : ℝ} (ha : 0<a) :
    √a / π * (∫ s in Ioi a, 1 / (s * √(s-a))) = 1 := by
  have h := density ha (fun _ => 1) (by simpa using cauchy_int)
  simp only [weight,mul_one,cauchy_mass] at h
  rw [div_mul_eq_mul_div,h,div_self pi_pos.ne']

end UV.ScalarRim
