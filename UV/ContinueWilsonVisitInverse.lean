import UV.ContinueWilsonVisitHeat
import UV.ContinueWilsonVisitLengthTest

/-! The displaced kernel of (1−Δ)⁻² at h eⱼ. It is obtained by integrating
the full heat series; the infrared constant mode is present in the charged
operator. The displacement interval excludes its diagonal singularity. -/

noncomputable section
open Real Set Filter Finset MeasureTheory
open UV.ContinueNormalHolonomy
open scoped ENNReal
namespace UV

theorem wilson_heat_four_lattice {t : ℝ} (ht : 0<t) (h : ℝ) (j : Fin 4) :
    wilsonAxisHeat t h = ∑' p : Fin 4 → ℤ, exp (-t*(∑ i, (p i:ℝ)^2))*cos ((p j:ℝ)*h) := by
  let f (i : Fin 4) (k : ℤ) := exp (-t*(k:ℝ)^2) * (if i=j then cos ((k:ℝ)*h) else 1)
  let a := fun k : ℤ => exp (-t*(k:ℝ)^2)
  have ha : Summable a := by simpa only [a,neg_mul] using ExtendNativeHolonomy.normalWinding_gaussian_summable ht
  have hf (i) : Integrable (f i) Measure.count := by
    apply integrable_count_iff.mpr
    apply ha.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_pos _).le]
    apply mul_le_of_le_one_right (exp_pos _).le
    split_ifs
    · exact abs_cos_le_one _
    · simp
  have he (p : Fin 4 → ℤ) : exp (-t*(∑ i, (p i:ℝ)^2))*cos ((p j:ℝ)*h) = ∏ i, f i (p i) := by
    simp only [f,prod_mul_distrib,Fintype.prod_ite_eq',mul_sum,exp_sum]
  have hpi : Measure.pi (fun _ : Fin 4 => (Measure.count : Measure ℤ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro k
    rw [←Set.univ_pi_singleton k,Measure.pi_pi,Set.univ_pi_singleton]
    simp
  have hprod := Integrable.fintype_prod hf
  rw [hpi] at hprod
  rw [wilson_axis_heat_fourier ht]
  simp_rw [he]
  rw [←show (∫ p : Fin 4 → ℤ, ∏ i, f i (p i) ∂Measure.count) = ∑' p : Fin 4 → ℤ, ∏ i, f i (p i) by
    rw [integral_countable' hprod]; simp,←hpi,integral_fintype_prod_eq_prod]
  have hi (i : Fin 4) : (∫ k : ℤ, f i k ∂Measure.count) = if i=j then ∑' k : ℤ, a k*cos ((k:ℝ)*h) else normalTheta t 0 := by
    rw [integral_countable' (hf i)]
    by_cases hij : i=j <;> simp [f,a,hij,normalTheta]
  simp_rw [hi]
  rw [Fin.prod_univ_succAbove _ j]
  simp [a,Fin.succAbove_ne]

theorem wilson_axis_heat_measurable : Measurable (fun z : ℝ × ℝ => wilsonAxisHeat z.1 z.2) := by
  have htheta : Measurable (fun p : ℝ × ℝ => normalTheta p.1 p.2) := by
    have hx (k : ℤ) : Measurable (fun z : ℝ × ℝ => exp (-z.1*((k:ℝ)-z.2)^2)) := by fun_prop
    have hm := (Measurable.nnreal_tsum (fun k => (hx k).real_toNNReal)).coe_nnreal_real
    convert hm using 1
    funext z
    simp only [normalTheta,NNReal.coe_tsum,Real.coe_toNNReal _ (exp_pos _).le]
  unfold wilsonAxisHeat
  exact (((by fun_prop : Measurable (fun z : ℝ × ℝ => √(π/z.1))).mul
    (htheta.comp (show Measurable (fun z : ℝ × ℝ => (π^2/z.1,z.2/(2*π))) by fun_prop))).mul
    ((htheta.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ))))).pow_const 3))

def wilsonDisplacedKernel (h : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), t*exp (-t)*wilsonAxisHeat t h

private def heatBound (t : ℝ) : ℝ :=
  (Ioc (0:ℝ) 1).indicator (fun _ => 8*π^2*(normalTheta 1 0)^4) t +
    (normalTheta 1 0)^4*(t*exp (-t))

private theorem heatBound_integrable : IntegrableOn heatBound (Ioi 0) := by
  have h : Integrable (fun t : ℝ => (Ioc (0:ℝ) 1).indicator (fun _ => 8*π^2*(normalTheta 1 0)^4) t) := by
    rw [integrable_indicator_iff measurableSet_Ioc]; exact integrableOn_const (by simp)
  have htail : IntegrableOn (fun t : ℝ => t*exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) le_rfl
  exact h.integrableOn.add (htail.const_mul _)

theorem wilson_axis_short_heat_integrand {t h : ℝ} (ht : 0<t) (ht1 : t≤1) (hh : h∈Icc (1:ℝ) 2) :
    t*exp (-t)*wilsonAxisHeat t h ≤ 8*π^2*(normalTheta 1 0)^4 := by
  apply le_trans (mul_le_mul_of_nonneg_left ((wilson_axis_heat_bounds ht hh).1 ht1) (by positivity))
  have he : (1/(8*t))*exp (-(1/(8*t))) ≤ 1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp (1/(8*t))]
  have hC : 0 ≤ 8*π^2*(normalTheta 1 0)^4 := by positivity
  calc
    _ = (8*π^2*(normalTheta 1 0)^4) * (exp (-t)*((1/(8*t))*exp (-(1/(8*t))))) := by field_simp
    _ ≤ (8*π^2*(normalTheta 1 0)^4) := by
      apply mul_le_of_le_one_right hC
      exact (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))).trans he

private theorem heat_dominated {t h : ℝ} (ht : 0<t) (hh : h∈Icc (1:ℝ) 2) :
    t*exp (-t)*wilsonAxisHeat t h ≤ heatBound t := by
  have hb := wilson_axis_heat_bounds ht hh
  unfold heatBound
  by_cases ht1 : t≤1
  · rw [Set.indicator_of_mem (show t∈Ioc (0:ℝ) 1 from ⟨ht,ht1⟩)]
    exact (wilson_axis_short_heat_integrand ht ht1 hh).trans (le_add_of_nonneg_right (by positivity))
  · have hnot : t ∉ Ioc (0:ℝ) 1 := fun h => ht1 h.2
    rw [Set.indicator_of_notMem hnot,zero_add,mul_comm ((normalTheta 1 0)^4)]
    exact mul_le_mul_of_nonneg_left (hb.2 (le_of_lt (lt_of_not_ge ht1))) (by positivity)

theorem wilson_displaced_integrable {h : ℝ} (hh : h∈Icc (1:ℝ) 2) :
    IntegrableOn (fun t : ℝ => t*exp (-t)*wilsonAxisHeat t h) (Ioi 0) := by
  have hm := wilson_axis_heat_measurable.comp (measurable_id.prodMk (measurable_const (a := h)))
  apply heatBound_integrable.mono' ((measurable_id.mul measurable_id.neg.exp).mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖t*exp (-t)*wilsonAxisHeat t h‖ ≤ heatBound t
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.le (exp_pos _).le) (wilson_axis_heat_pos ht h).le)]
  exact heat_dominated ht hh

theorem wilson_displaced_positive {h : ℝ} (hh : h∈Icc (1:ℝ) 2) : 0 < wilsonDisplacedKernel h := by
  have hp (t : ℝ) (ht : 0<t) : 0<t*exp (-t)*wilsonAxisHeat t h :=
    mul_pos (mul_pos ht (exp_pos _)) (wilson_axis_heat_pos ht h)
  rw [wilsonDisplacedKernel,integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) (wilson_displaced_integrable hh)]
  have hsub : Ioo (0:ℝ) 1 ⊆ Function.support (fun t => t*exp (-t)*wilsonAxisHeat t h) ∩ Ioi 0 :=
    fun t ht => ⟨(hp t ht.1).ne',ht.1⟩
  rw [Measure.restrict_apply' measurableSet_Ioi]
  exact (by simp : 0<volume (Ioo (0:ℝ) 1)).trans_le (measure_mono hsub)

theorem wilson_displaced_bounded : ∃ C : ℝ, ∀ h∈Icc (1:ℝ) 2, ‖wilsonDisplacedKernel h‖≤C := by
  use ∫ t in Ioi (0:ℝ), heatBound t
  intro h hh
  rw [Real.norm_of_nonneg (wilson_displaced_positive hh).le]
  exact integral_mono_ae (wilson_displaced_integrable hh) heatBound_integrable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => heat_dominated ht hh)

private theorem heat_measurable_swapped :
    Measurable ((fun z : ℝ × ℝ => wilsonAxisHeat z.1 z.2) ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ)) :=
  Measurable.comp wilson_axis_heat_measurable measurable_swap

private theorem heat_measure_integrand :
    Measurable (fun z : ℝ × ℝ => z.2 * exp (-z.2) * wilsonAxisHeat z.2 z.1) := by
  have h : Measurable (fun z : ℝ × ℝ => z.2 * exp (-z.2)) :=
    (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).mul measurable_snd.neg.exp
  exact h.mul heat_measurable_swapped

theorem wilson_displaced_measurable : Measurable wilsonDisplacedKernel := by
  unfold wilsonDisplacedKernel
  exact (heat_measure_integrand.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

end UV
