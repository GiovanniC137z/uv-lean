import UV.KernelMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The actual positive gamma law of `eq:power-family` and the exact
inverse-moment formula and sharp threshold of `eq:gamma-inverse-moments`.
The divergent endpoint is represented by an extended nonnegative integral. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

def powerKernelDensity (b ν τ : ℝ) : ℝ :=
  b ^ ν / Real.Gamma ν * τ ^ (ν - 1) * Real.exp (-b * τ)

def powerKernelMeasure (b ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun τ => ENNReal.ofReal (powerKernelDensity b ν τ))

theorem powerKernelDensity_measurable (b ν : ℝ) :
    Measurable (powerKernelDensity b ν) := by
  unfold powerKernelDensity
  fun_prop

theorem powerKernelDensity_pos {b ν τ : ℝ} (hb : 0 < b) (hν : 0 < ν)
    (hτ : 0 < τ) : 0 < powerKernelDensity b ν τ := by
  unfold powerKernelDensity
  positivity

theorem powerKernel_weighted_density (b ν β : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (-β) * powerKernelDensity b ν τ =
      (b ^ ν / Real.Gamma ν) *
        (τ ^ (ν - β - 1) * Real.exp (-b * τ)) := by
  unfold powerKernelDensity
  rw [show ν - β - 1 = -β + (ν - 1) by ring, Real.rpow_add hτ]
  ring

theorem gammaCore_integrable_iff {b s : ℝ} (hb : 0 < b) :
    IntegrableOn (fun τ : ℝ => τ ^ s * Real.exp (-b * τ)) (Ioi 0) ↔ -1 < s := by
  constructor
  · intro hi
    have hsmall : IntegrableOn (fun τ : ℝ => Real.exp b * (τ ^ s * Real.exp (-b * τ))) (Ioo 0 1) :=
      (hi.mono_set Ioo_subset_Ioi_self).const_mul (Real.exp b)
    have hp : IntegrableOn (fun τ : ℝ => τ ^ s) (Ioo 0 1) := by
      apply hsmall.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le s)]
      have he : 1 ≤ Real.exp (b + (-b * τ)) := by
        apply Real.one_le_exp_iff.mpr
        nlinarith [hb, hτ.2]
      calc
        τ ^ s ≤ τ ^ s * Real.exp (b + (-b * τ)) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hτ.1.le s) he
        _ = Real.exp b * (τ ^ s * Real.exp (-b * τ)) := by
          rw [Real.exp_add]
          ring
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hp
  · intro hs
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs (by norm_num) hb

theorem powerKernel_weighted_integrable_iff {b ν β : ℝ}
    (hb : 0 < b) (hν : 0 < ν) :
    IntegrableOn (fun τ : ℝ => τ ^ (-β) * powerKernelDensity b ν τ) (Ioi 0) ↔
      β < ν := by
  have hc : b ^ ν / Real.Gamma ν ≠ 0 := by positivity
  have he : (fun τ : ℝ => τ ^ (-β) * powerKernelDensity b ν τ) =ᵐ[volume.restrict (Ioi 0)]
      (fun τ => (b ^ ν / Real.Gamma ν) *
        (τ ^ (ν - β - 1) * Real.exp (-b * τ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact powerKernel_weighted_density b ν β hτ
  rw [IntegrableOn, integrable_congr he, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc),
    ← IntegrableOn, gammaCore_integrable_iff hb]
  constructor <;> intro h <;> linarith

theorem powerKernel_weighted_integral {b ν β : ℝ}
    (hb : 0 < b) (_hν : 0 < ν) (hβ : β < ν) :
    (∫ τ : ℝ in Ioi 0, τ ^ (-β) * powerKernelDensity b ν τ) =
      b ^ β * Real.Gamma (ν - β) / Real.Gamma ν := by
  have he : (fun τ : ℝ => τ ^ (-β) * powerKernelDensity b ν τ) =ᵐ[volume.restrict (Ioi 0)]
      (fun τ => (b ^ ν / Real.Gamma ν) *
        (τ ^ (ν - β - 1) * Real.exp (-b * τ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact powerKernel_weighted_density b ν β hτ
  rw [integral_congr_ae he, integral_const_mul]
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := 1) (q := ν - β - 1) (b := b) (by norm_num) (by linarith) hb
  simp only [Real.rpow_one, div_one, mul_one,
    show ν - β - 1 + 1 = ν - β by ring] at hg
  rw [hg]
  have hp : b ^ ν * b ^ (-(ν - β)) = b ^ β := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  calc
    _ = (b ^ ν * b ^ (-(ν - β))) * Real.Gamma (ν - β) / Real.Gamma ν := by ring
    _ = _ := by rw [hp]

theorem powerKernel_inverseMoment_eq {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) (β : ℝ) :
    inverseMoment (powerKernelMeasure b ν) β =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (-β) * powerKernelDensity b ν τ) := by
  unfold inverseMoment powerKernelMeasure
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  simp only [inter_self]
  have hm : Measurable (fun τ : ℝ => ENNReal.ofReal (τ ^ (-β))) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _
    (powerKernelDensity_measurable b ν).ennreal_ofReal hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro τ hτ
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (powerKernelDensity_pos hb hν hτ).le]
  congr 1
  ring

theorem powerKernel_inverseMoment_finite_iff {b ν β : ℝ}
    (hb : 0 < b) (hν : 0 < ν) :
    inverseMoment (powerKernelMeasure b ν) β < ∞ ↔ β < ν := by
  rw [powerKernel_inverseMoment_eq hb hν]
  have hn : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ τ ^ (-β) * powerKernelDensity b ν τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg hτ.le _) (powerKernelDensity_pos hb hν hτ).le
  have hm : AEStronglyMeasurable (fun τ : ℝ => τ ^ (-β) * powerKernelDensity b ν τ)
      (volume.restrict (Ioi 0)) := by
    exact ((measurable_id.pow_const (-β)).mul (powerKernelDensity_measurable b ν)).aestronglyMeasurable
  rw [← hasFiniteIntegral_iff_ofReal hn]
  exact (and_iff_right hm).symm.trans (powerKernel_weighted_integrable_iff hb hν)

theorem powerKernel_inverseMoment {b ν β : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (hβ : β < ν) :
    inverseMoment (powerKernelMeasure b ν) β =
      ENNReal.ofReal (b ^ β * Real.Gamma (ν - β) / Real.Gamma ν) := by
  rw [powerKernel_inverseMoment_eq hb hν, ← powerKernel_weighted_integral hb hν hβ]
  symm
  apply ofReal_integral_eq_lintegral_ofReal ((powerKernel_weighted_integrable_iff hb hν).mpr hβ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact mul_nonneg (Real.rpow_nonneg hτ.le _) (powerKernelDensity_pos hb hν hτ).le

theorem powerKernel_inverseMoment_infinite {b ν β : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (hβ : ν ≤ β) :
    inverseMoment (powerKernelMeasure b ν) β = ∞ := by
  by_contra h
  have := (powerKernel_inverseMoment_finite_iff hb hν).mp (lt_top_iff_ne_top.mpr h)
  linarith

theorem powerKernelMeasure_probability {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) :
    IsProbabilityMeasure (powerKernelMeasure b ν) := by
  constructor
  rw [powerKernelMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := powerKernel_inverseMoment (β := 0) hb hν hν
  rw [powerKernel_inverseMoment_eq hb hν] at h
  simpa only [neg_zero, Real.rpow_zero, one_mul, sub_zero,
    div_self (Real.Gamma_pos_of_pos hν).ne', ENNReal.ofReal_one] using h

theorem powerKernelMeasure_integral {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)
    (f : ℝ → ℝ) :
    (∫ τ, f τ ∂powerKernelMeasure b ν) =
      ∫ τ : ℝ in Ioi 0, powerKernelDensity b ν τ * f τ := by
  unfold powerKernelMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (powerKernelDensity_measurable b ν).ennreal_ofReal
    (ae_of_all _ (fun τ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro τ hτ
  dsimp only
  rw [ENNReal.toReal_ofReal (powerKernelDensity_pos hb hν hτ).le, smul_eq_mul]

theorem powerKernel_laplace {b ν z : ℝ} (hb : 0 < b) (hν : 0 < ν) (hz : 0 ≤ z) :
    laplace (powerKernelMeasure b ν) z = (1 + z / b) ^ (-ν) := by
  rw [laplace, powerKernelMeasure_integral hb hν]
  have he (τ : ℝ) : powerKernelDensity b ν τ * Real.exp (-τ * z) =
      (b ^ ν / Real.Gamma ν) * (τ ^ (ν - 1) * Real.exp (-(b + z) * τ)) := by
    unfold powerKernelDensity
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := 1) (q := ν - 1) (b := b + z) (by norm_num) (by linarith) (by linarith)
  simp only [Real.rpow_one, div_one, mul_one, sub_add_cancel] at hg
  rw [hg, Real.rpow_neg (by linarith : 0 ≤ b + z), Real.rpow_neg (by positivity) ν]
  have hbase : 1 + z / b = (b + z) / b := by field_simp
  rw [hbase, Real.div_rpow (by linarith) hb.le]
  field_simp [(Real.Gamma_pos_of_pos hν).ne', (Real.rpow_pos_of_pos hb ν).ne',
    (Real.rpow_pos_of_pos (by linarith : 0 < b + z) ν).ne']

theorem powerKernelMeasure_no_atom (b ν x : ℝ) : powerKernelMeasure b ν {x} = 0 := by
  unfold powerKernelMeasure
  exact measure_singleton x

theorem powerKernelMeasure_no_positive_gap {b ν ε : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (hε : 0 < ε) :
    0 < powerKernelMeasure b ν (Ioo 0 ε) := by
  apply pos_iff_ne_zero.mpr
  unfold powerKernelMeasure
  intro hzero
  have hnull := (withDensity_apply_eq_zero (powerKernelDensity_measurable b ν).ennreal_ofReal).mp hzero
  have hset : {x : ℝ | ENNReal.ofReal (powerKernelDensity b ν x) ≠ 0} ∩ Ioo 0 ε = Ioo 0 ε := by
    apply inter_eq_right.mpr
    intro x hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (powerKernelDensity_pos hb hν hx.1))
  rw [hset, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self, Real.volume_Ioo] at hnull
  have : ε ≤ 0 := by simpa only [sub_zero, ENNReal.ofReal_eq_zero] using hnull
  linarith

theorem powerKernelMeasure_integrable_iff {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)
    (f : ℝ → ℝ) :
    Integrable f (powerKernelMeasure b ν) ↔
      IntegrableOn (fun τ => powerKernelDensity b ν τ * f τ) (Ioi 0) := by
  unfold powerKernelMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (powerKernelDensity_measurable b ν).ennreal_ofReal
    (ae_of_all _ (fun τ => ENNReal.ofReal_lt_top))]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [ENNReal.toReal_ofReal (powerKernelDensity_pos hb hν hτ).le, smul_eq_mul]

theorem gammaPositiveShapeCore_integrable_iff {ν r : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun τ : ℝ => τ ^ (ν - 1) * Real.exp (-r * τ)) (Ioi 0) ↔ 0 < r := by
  constructor
  · intro hi
    by_contra hr
    have hr0 : r ≤ 0 := le_of_not_gt hr
    have hp : IntegrableOn (fun τ : ℝ => τ ^ (ν - 1)) (Ioi 0) := by
      apply hi.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hτ.le _)
        (Real.one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr hr0) hτ.le))
    exact not_integrableOn_Ioi_rpow (ν - 1) hp
  · intro hr
    exact (gammaCore_integrable_iff hr).mpr (by linarith)

theorem powerKernel_exponential_density (b ν ε τ : ℝ) :
    powerKernelDensity b ν τ * Real.exp (ε * τ) =
      (b ^ ν / Real.Gamma ν) *
        (τ ^ (ν - 1) * Real.exp (-(b - ε) * τ)) := by
  unfold powerKernelDensity
  calc
    _ = (b ^ ν / Real.Gamma ν) *
        (τ ^ (ν - 1) * (Real.exp (-b * τ) * Real.exp (ε * τ))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- The power-kernel law has a strictly open exponential-moment threshold;
its endpoint differs from the stable-half tempered law. -/
theorem powerKernel_exponential_integrable_iff {b ν : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (ε : ℝ) :
    Integrable (fun τ : ℝ => Real.exp (ε * τ)) (powerKernelMeasure b ν) ↔ ε < b := by
  rw [powerKernelMeasure_integrable_iff hb hν]
  simp_rw [powerKernel_exponential_density]
  rw [IntegrableOn, integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (by positivity : b ^ ν / Real.Gamma ν ≠ 0)),
    ← IntegrableOn, gammaPositiveShapeCore_integrable_iff hν]
  constructor <;> intro h <;> linarith

theorem powerKernel_exponential_integral {b ν ε : ℝ}
    (hb : 0 < b) (hν : 0 < ν) (hε : ε < b) :
    (∫ τ : ℝ, Real.exp (ε * τ) ∂powerKernelMeasure b ν) =
      (b / (b - ε)) ^ ν := by
  rw [powerKernelMeasure_integral hb hν]
  simp_rw [powerKernel_exponential_density]
  rw [integral_const_mul]
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (p := 1) (q := ν - 1) (b := b - ε) (by norm_num) (by linarith) (by linarith)
  simp only [Real.rpow_one, div_one, mul_one, sub_add_cancel] at hg
  rw [hg, Real.rpow_neg (by linarith : 0 ≤ b - ε), Real.div_rpow hb.le (by linarith)]
  field_simp [(Real.Gamma_pos_of_pos hν).ne',
    (Real.rpow_pos_of_pos (by linarith : 0 < b - ε) ν).ne']

end UV
