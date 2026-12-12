import UV.PairPlaneWave

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

theorem b_int (d : ℕ) (hL : 0 < L) : IntegrableOn (b d L) (Ioi 0) := by
  have hn : 3 ≤ Fintype.card (I d) := by simp [I]; omega
  obtain ⟨C,hC,h⟩ := normal_shell_pair_sharp (I d) (by omega)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one
  have htail : IntegrableOn (b d L) (Ioi 1) := by
    apply (hi.integrable.const_mul (C/L^4)).mono' (b_cont d L).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hpos : 0 < v := zero_lt_one.trans hv
    rw [Real.norm_of_nonneg (b_range d L v).1]
    apply (h (ray d L v)).trans
    have ha : ‖ray d L v‖ = L*√v := by
      rw [ray,norm_smul,(axis d).property,mul_one,Real.norm_of_nonneg (by positivity)]
    rw [ha,Real.rpow_neg hpos.le,Real.rpow_two,
      show C/L^4*(v^2)⁻¹ = C/(L*√v)^4 by
        rw [mul_pow,show √v^4=(√v^2)^2 by ring,sq_sqrt hpos.le]; ring]
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      ((pow_le_pow_left₀ (by positivity) (by linarith : L*√v ≤ 1+L*√v) 4).trans
        (pow_le_pow_right₀ (by simp; positivity) (by omega)))
  exact (integrableOn_union.mpr ⟨(b_cont d L).continuousOn.integrableOn_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)),htail⟩).mono_set (by intro v; simp; grind)

def g (t : ℝ) (k : P) := exp (-t*‖k‖^2)
theorem g_mass (ht : 0 < t) : (∫ k, g t k) = π/t := by
  simpa [g,P] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=P) ht

theorem g_int (ht : 0 < t) : Integrable (g t) := by
  by_contra h
  exact (by positivity : π/t ≠ 0) ((g_mass ht).symm.trans (integral_undef h))

open ShellHeat in
theorem gauss_cos (ht : 0 < t) (z : P) :
    (∫ k, g t k * cos ⟪k,z⟫) = π/t * exp (-‖z‖^2/(4*t)) := by
  have hi : Integrable (fun k => (g t k:ℂ) * wave z k) := by
    apply (g_int ht).mono' (by unfold g wave; fun_prop)
    filter_upwards with k
    rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ g t k from (exp_pos _).le)]
  have hc := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V:=P)
    (by simpa using ht : 0 < (t:ℂ).re) Complex.I z
  have hh : (∫ k, (g t k:ℂ) * wave z k) =
      ((π/t*exp (-‖z‖^2/(4*t)):ℝ):ℂ) := by
    unfold g wave
    simp_rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,
      ← Complex.exp_add]
    rw [hc,Complex.I_sq]
    norm_num [P]
  have hr := integral_re hi
  rw [hh] at hr
  change _ = π/t*exp (-‖z‖^2/(4*t)) at hr
  simpa [wave,Complex.exp_re,real_inner_comm z] using hr

theorem W_laplace (d : ℕ) (L : ℝ) (ht : 0 < t) :
    W d L t = t * ∫ v in Ioi (0:ℝ), exp (-t*v)*b d L v := by
  let f (k : P) (p : Y d × Y d) := g t k * cos ⟪k,diff L p⟫
  have hi : Integrable (Function.uncurry f) (volume.prod (pair d)) := by
    apply ((g_int ht).mul_prod (integrable_const (1:ℝ))).mono'
      (by unfold Function.uncurry f g; fun_prop)
    filter_upwards with p
    simp only [Function.uncurry,f,norm_mul,Real.norm_of_nonneg
      (show 0 ≤ g t p.1 from (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (show 0 ≤ g t p.1 from (exp_pos _).le)
  have h := integral_integral_swap hi
  unfold f at h
  simp_rw [integral_const_mul,cosine_pair,gauss_cos ht] at h
  unfold g at h
  rw [radial (fun v => exp (-t*v)*b d L v),integral_const_mul] at h
  change _ = π/t * W d L t at h
  field_simp at h
  simpa only [neg_mul] using h.symm

theorem b_mass (d : ℕ) (hL : 0 < L) :
    (∫ v in Ioi (0:ℝ), b d L v) = mass d L := by
  have h : Tendsto (fun t => ∫ v in Ioi (0:ℝ), exp (-t*v)*b d L v) (𝓝[>] 0)
      (𝓝 (∫ v in Ioi (0:ℝ), b d L v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (b d L)
      (.of_forall fun _ => by fun_prop) ?_ (b_int d hL) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (b_range d L v).1]
      exact mul_le_of_le_one_left (b_range d L v).1
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mem_Ioi.mp ht).le)
          (mem_Ioi.mp hv).le))
    filter_upwards with v
    simpa using (show Continuous (fun t : ℝ => exp (-t*v)*b d L v) by fun_prop).continuousAt
      |>.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  apply tendsto_nhds_unique h
  apply (W_limit d hL).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [W_laplace d L hp,mul_div_cancel_left₀ _ hp.ne']

end UV.PairPlane
