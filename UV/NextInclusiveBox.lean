import UV.LocalFinishPort

/-! Independent positive duration variables for a single history sewn to its adjoint. -/
noncomputable section
namespace UV.Inclusive
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

theorem line {d : ℝ} (hd : 0 < d) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (exp (-(d*t)))) = ENNReal.ofReal d⁻¹ := by
  simp_rw [←neg_mul]
  rw [←ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0)
    (.of_forall (fun _ => exp_nonneg _)), integral_exp_mul_Ioi (neg_lt_zero.mpr hd),mul_zero,
    exp_zero, neg_div_neg_eq,one_div]

theorem segment {d δ : ℝ} (hd : 0 < d) (hδ : 0<δ) :
    (∫⁻ t in Ioi (0:ℝ), (Iic (δ/d)).indicator
      (fun x => ENNReal.ofReal (exp (-(d*x)))) t) =
      ENNReal.ofReal ((1-exp (-δ))*d⁻¹) := by
  rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  have hf : IntervalIntegrable (fun x : ℝ => exp (-(d*x))) volume 0 (δ/d) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv := (div_pos hδ hd).le
  rw [←ofReal_integral_eq_lintegral_ofReal (hf.1)
    (.of_forall (fun _ => exp_nonneg _)),← intervalIntegral.integral_of_le hv]
  simp_rw [←neg_mul]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hd.ne'),
    integral_exp,mul_zero,exp_zero,neg_mul,mul_div_cancel₀ _ hd.ne',smul_eq_mul]
  congr 1
  ring

variable {h : ℕ}
def cost (d : Fin h → ℝ) (g : (Fin h → ℝ) → ℝ) :=
  ∫⁻ t in SewnFlags.positiveDurations h,
    ENNReal.ofReal (g t ^ 2 * ∏ i, exp (-(d i*t i)))

theorem box (d : Fin h → ℝ) (hd : ∀ i, 0<d i) (g : (Fin h → ℝ) → ℝ)
    (hg : ∀ t ∈ SewnFlags.positiveDurations h, g t ∈ Icc 0 1)
    {δ : ℝ} (hδ : 0<δ)
    (hl : ∀ t ∈ SewnFlags.positiveDurations h, (∀ i,t i ≤ δ/d i) → 1/2≤g t) :
    ENNReal.ofReal ((1-exp (-δ))^h/4*∏ i,(d i)⁻¹) ≤ cost d g ∧
    cost d g ≤ ENNReal.ofReal (∏ i,(d i)⁻¹) := by
  let f := fun i (x:ℝ) => ENNReal.ofReal (exp (-(d i*x)))
  let b := fun i => (Iic (δ/d i)).indicator (f i)
  have md : MeasurableSet (SewnFlags.positiveDurations h) :=
    SewnFlags.positiveDurations_measurable h
  have mf : ∀ i, Measurable (f i) := by unfold f; fun_prop
  have mb : ∀ i, Measurable (b i) := fun i => (mf i).indicator measurableSet_Iic
  have he : 0 ≤ 1-exp (-δ) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hn (i : Fin h) : 0 ≤ (d i)⁻¹ := inv_nonneg.mpr (hd i).le
  have q (t : Fin h → ℝ) : ENNReal.ofReal (g t ^ 2 * ∏ i, exp (-(d i*t i))) =
      ENNReal.ofReal (g t ^ 2) * ∏ i,f i (t i) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_prod_of_nonneg (fun _ _ => exp_nonneg _)]
  constructor
  · trans ENNReal.ofReal (1/4) * (∫⁻ t in SewnFlags.positiveDurations h, ∏ i,b i (t i))
    · rw [SewnFlags.positiveDurations_measure,network_lintegral_fintype_prod _ b mb]
      unfold b f
      simp_rw [segment (hd _) hδ]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg he (hn i)),
        ← ENNReal.ofReal_mul (by norm_num),Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem md] with t ht
    rw [q]
    by_cases m : ∀ i,t i ≤ δ/d i
    · have hEq : ∀ i, b i (t i) = f i (t i) :=
        fun i => indicator_of_mem (show t i ∈ Iic (δ/d i) from m i) _
      simp_rw [hEq]
      gcongr
      nlinarith [hl t ht m]
    push Not at m
    obtain ⟨i,hi⟩ := m
    have hz : b i (t i) = 0 := indicator_of_notMem (show t i ∉ Iic (δ/d i) from not_le.mpr hi) _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
    exact zero_le _
  trans ∫⁻ t in SewnFlags.positiveDurations h, ∏ i,f i (t i)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem md] with t ht
    rw [q]
    exact mul_le_of_le_one_left' (by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (hg t ht).1 (hg t ht).2))
  rw [SewnFlags.positiveDurations_measure,network_lintegral_fintype_prod _ f mf]
  unfold f
  simp_rw [line (hd _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]

end UV.Inclusive
