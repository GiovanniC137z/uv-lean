import UV.EditionMassAbel

/-! The Abel transform of the actual square-root cut. The fixed triangle
allows atoms of a finite measure at any point, including zero. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass
open scoped Topology
variable {R : ℝ} {c d : ℝ → ℝ → ℝ}

theorem beta_int : IntegrableOn beta (Ioo 0 1) := by
  have hi := Complex.betaIntegral_convergent (u:=1/2) (v:=1/2) (by norm_num) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
  apply (IntegrableOn.mono_set hi.norm Ioo_subset_Ioc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := sub_pos.mpr hx.2
  dsimp only [beta]
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.norm_cpow_eq_rpow_re_of_pos hx',
    Real.sqrt_eq_rpow,← Real.rpow_neg (mul_nonneg hx.1.le hx'.le),Real.mul_rpow hx.1.le hx'.le]
  norm_num

theorem triCompact (R : ℝ) : IsCompact (triangle R) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)

theorem point {x v t : ℝ} (h : (x,v) ∈ triangle R) (ht : t ∈ Ioo 0 1) :
    (v+t*(x-v),v) ∈ triangle R := by
  have h₁ : 0 ≤ t*(x-v) := mul_nonneg ht.1.le (sub_nonneg.mpr h.2)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr (show v≤x from h.2)) ht.2.le
  exact ⟨⟨⟨by linarith [h.1.2.1], by linarith [h.1.1.2]⟩,h.1.2⟩,le_add_of_nonneg_right h₁⟩

def coeff (c d : ℝ → ℝ → ℝ) (U v : ℝ) := c U v / 2 + (U-v)*d U v

def form (c : ℝ → ℝ → ℝ) (x v : ℝ) :=
  (x-v) * ∫ t in Ioo 0 1, integrand c id (x,v) t

def cut (c : ℝ → ℝ → ℝ) (y v : ℝ) := √(y-v)*c y v

theorem change_slot {v x : ℝ} (hv : v ≤ x) (c : ℝ → ℝ → ℝ) :
    (∫ y in Icc v x, (√(x-y))⁻¹*cut c y v) = form c x v := by
  rcases hv.eq_or_lt with h|h
  · simp [h,form]
  let f (y : ℝ) := (√(x-y))⁻¹*cut c y v
  have hp := sub_pos.mpr h
  have he := intervalIntegral.integral_comp_mul_add (a:=0) (b:=1) f hp.ne' v
  rw [mul_zero,zero_add,mul_one,sub_add_cancel, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hv,←setIntegral_congr_set Ioo_ae_eq_Ioc,smul_eq_mul] at he
  rw [form,integral_Icc_eq_integral_Ioc]
  have eq : (∫ t in Ioo (0:ℝ) 1, integrand c id (x,v) t) = ∫ t in Ioo 0 1, f ((x-v)*t+v) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht' := sub_pos.mpr ht.2
    have ht0 := ht.1
    dsimp only [integrand,id_eq,f,cut,beta]
    rw [show x-((x-v)*t+v)=(x-v)*(1-t) by ring,add_sub_cancel_right,
      mul_comm (x-v) t, add_comm _ v, sqrt_mul hp.le, sqrt_mul ht0.le, sqrt_mul ht0.le]
    field_simp
    generalize c _ v = C
    generalize h : √t = a
    have hs : a^2 = t := by rw [←h,sq_sqrt ht0.le]
    rw [←hs]
    ring
  rw [eq,he,mul_inv_cancel_left₀ hp.ne']

theorem integrable_weight (x : ℝ) : IntegrableOn (fun t : ℝ => (√(x-t))⁻¹) (Icc 0 x) := by
  rcases le_or_gt x 0 with h|h
  · rcases h.eq_or_lt with he|he
    · simp [he]
    · simp [Icc_eq_empty_of_lt he]
  have i := (intervalIntegral.intervalIntegrable_rpow' (a:=x) (b:=0)
    (by norm_num : -1 < -(1/2:ℝ))).comp_sub_left x
  have hi : IntervalIntegrable (fun t : ℝ => (x-t)^(-(1/2):ℝ)) volume 0 x := by
    simpa using i
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mp hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [rpow_neg (sub_nonneg.mpr hy.2),sqrt_eq_rpow]

theorem smooth (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hc : ContinuousOn (Function.uncurry c) (triangle R)) {x : ℝ} (hx : x ∈ Icc 0 R) :
    (∫ y in Icc 0 x, (√(x-y))⁻¹ * ∫ v in Ico 0 y, cut c y v ∂ν) =
      ∫ v in Icc 0 x, form c x v ∂ν := by
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hs : IsClosed S := isClosed_le continuous_snd continuous_fst
  let F := S.indicator (Function.uncurry (cut c))
  let W (y : ℝ) := (√(x-y))⁻¹
  let M := (volume.restrict (Icc 0 x)).prod (ν.restrict (Icc 0 x))
  have c0 : ContinuousOn (Function.uncurry (cut c)) (triangle R) :=
    ((continuous_fst.sub continuous_snd).sqrt.continuousOn.mul hc)
  have hF : Integrable (fun p => W p.1 * F p) M := by
    obtain ⟨B,hB⟩ := (triCompact R).exists_bound_of_continuousOn c0
    have hM : Integrable (fun p : ℝ × ℝ => W p.1) M :=
      (integrable_weight x).integrable.comp_fst _
    have hp : Integrable F M := by
      unfold M
      rw [Measure.prod_restrict]
      apply (integrable_indicator_iff hs.measurableSet).mpr
      unfold IntegrableOn
      rw [Measure.restrict_restrict hs.measurableSet]
      refine (c0.mono ?_).integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).inter_left hs)
      intro p ht
      exact ⟨⟨Icc_subset_Icc_right hx.2 ht.2.1,Icc_subset_Icc_right hx.2 ht.2.2⟩,ht.1⟩
    refine (hM.norm.mul_const |B|).mono' (hM.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    unfold M
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h : p ∈ S
    · rw [show F p = _ from indicator_of_mem h _]
      exact (hB p ⟨⟨Icc_subset_Icc_right hx.2 ht.1,Icc_subset_Icc_right hx.2 ht.2⟩,h⟩).trans
        (le_abs_self _)
    · simp [F,h]
  have left (y : ℝ) (hy : y ∈ Icc 0 x) :
      (∫ v in Icc 0 x, W y * F (y,v) ∂ν) = W y * ∫ v in Ico 0 y, cut c y v ∂ν := by
    have he : (fun v => F (y,v)) = (Iio y).indicator (cut c y) := by
      funext v
      rcases lt_trichotomy v y with h|h|h
      · simp [F,S,indicator,h,h.le]
      · simp [F,S,indicator,h,cut]
      · simp [F,S,indicator,h.not_ge,h.not_gt]
    rw [integral_const_mul,he,setIntegral_indicator measurableSet_Iio,
      show Icc 0 x ∩ Iio y = Ico 0 y by ext; simp; grind]
  rw [← setIntegral_congr_fun measurableSet_Icc (show EqOn
      (fun y => ∫ v in Icc 0 x, W y * F (y,v) ∂ν)
      (fun y => W y * ∫ v in Ico 0 y, cut c y v ∂ν) (Icc 0 x) from fun _ hy => left _ hy),
      integral_integral_swap (f:=fun y v => W y * F (y,v)) hF]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have he : (fun y => W y * F (y,v)) = (Ici v).indicator (fun y => W y * cut c y v) := by
    funext y; simp [F,S,indicator]
  dsimp only
  rw [he,setIntegral_indicator measurableSet_Ici,
    show Icc 0 x ∩ Ici v = Icc v x by ext; simp; grind]
  exact change_slot hv.2 c

end UV.EditionCut
