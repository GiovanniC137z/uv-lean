import UV.RootVisitIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Endpoint proper-time bound for a word of fixed positive total
displacement. The constants are uniform in D at fixed T. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits

def rate (ν D t : ℝ) := t^(-1-ν)*exp (-D^2/(4*t))

theorem measurable_rate (ν D : ℝ) : Measurable (rate ν D) := by unfold rate;fun_prop

theorem rate_nonnegative (ν D : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ rate ν D t := by
  unfold rate; positivity

theorem crude {t : ℝ} (ht : 0 < t) (ν D : ℝ) : rate ν D t ≤ t^(-1-ν) := by
  unfold rate
  exact mul_le_of_le_one_right (rpow_nonneg ht.le _)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem rate_zero {t D : ℝ} (ht : 0 < t) (hd : 0 < D) : rate 0 D t ≤ 4/D^2 := by
  rw [rate,sub_zero,rpow_neg_one,neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  calc
    t⁻¹ = 4/D^2*(D^2/(4*t)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (D^2/(4*t))])
      (by positivity)

theorem small_zero {T D : ℝ} (hd : 0 < D) (ht : 0 < T) :
    IntegrableOn (rate 0 D) (Ioc 0 T) ∧
    (∫ t in Ioc (0:ℝ) T, rate 0 D t) ≤ 4/D^2*T := by
  have i : IntegrableOn (fun _ => 4/D^2) (Ioc 0 T) := integrableOn_const (by simp)
  have h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), rate 0 D t ≤ 4/D^2 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => rate_zero hx.1 hd)
  have j := i.mono' (measurable_rate 0 D).aestronglyMeasurable (by
    filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with x hx ht'
    rwa [norm_of_nonneg (rate_nonnegative _ _ ht'.1)])
  refine ⟨j,(integral_mono_ae j i h).trans_eq ?_⟩
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht.le,mul_comm]

theorem log_budget {T D : ℝ} (hd : 0 < D) (ht : 0 < T) :
    IntegrableOn (rate 0 D) (Ioc 0 T) ∧
    (∫ t in Ioc (0:ℝ) T, rate 0 D t) ≤ (4+|log T|)*(1+|log D|) := by
  obtain ⟨hi,he⟩ := small_zero hd ht
  refine ⟨hi,?_⟩
  by_cases h : T ≤ D^2
  · have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/D^2)
    rw [div_mul_cancel₀ _ (by positivity)] at a
    nlinarith [abs_nonneg (log T),abs_nonneg (log D)]
  have hD := sq_pos_of_pos hd
  have hT := (lt_of_not_ge h).le
  have b := (small_zero hd hD).2
  rw [div_mul_cancel₀ _ hD.ne'] at b
  have hj : IntegrableOn (fun t : ℝ => 1/t) (Ioc (D^2) T) :=
    ((continuousOn_const.div continuousOn_id
      (show ∀ t ∈ Icc (D^2) T, t ≠ 0 from fun _ hx => (hD.trans_le hx.1).ne')).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have a : ∫ t in Ioc (D^2) T, rate 0 D t ≤ ∫ t in Ioc (D^2) T, 1/t := by
    refine integral_mono_ae (hi.mono_set (Ioc_subset_Ioc_left hD.le)) hj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hz
    simpa only [sub_zero,rpow_neg_one,one_div] using crude (hD.trans hz.1) 0 D
  rw [←intervalIntegral.integral_of_le hT,←intervalIntegral.integral_of_le hT,integral_one_div (by
    rw [uIcc_of_le hT]; exact fun he => hD.not_ge he.1),log_div ht.ne' hD.ne',log_pow] at a
  rw [←intervalIntegral.integral_of_le ht.le,
    ←intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le).mpr (small_zero hd hD).1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hi.mono_set (Ioc_subset_Ioc_left hD.le))),
    intervalIntegral.integral_of_le hD.le,intervalIntegral.integral_of_le hT]
  rw [intervalIntegral.integral_of_le hT] at a
  norm_num at a
  nlinarith [le_abs_self (log T),neg_le_abs (log D),abs_nonneg (log D),abs_nonneg (log T)]

end UV.RootVisits
