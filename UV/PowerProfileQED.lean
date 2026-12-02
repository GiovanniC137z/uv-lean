import UV.PowerKernelMeasure
import UV.LaplaceMellinMoments
import UV.GeneralQED

/-! The exact squared-profile threshold and massless coefficient in the
power-profile QED example. Divergence is retained as an extended integral. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

def powerProfile (a ν u : ℝ) : ℝ := (1 + a ^ 2 * u) ^ (-ν)

theorem powerKernelMeasure_nonnegative_support (b ν : ℝ) :
    powerKernelMeasure b ν (Iio 0) = 0 := by
  have hp : ∀ᵐ τ ∂powerKernelMeasure b ν, 0 < τ :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_Ioi)
  rw [ae_iff] at hp
  exact measure_mono_null (by intro τ hτ; exact not_lt.mpr hτ.le) hp

theorem powerProfile_square {a ν u : ℝ} (hu : 0 ≤ u) :
    powerProfile a ν u ^ 2 = (1 + a ^ 2 * u) ^ (-(2 * ν)) := by
  unfold powerProfile
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- Mellin at order one is the literal integral of this squared profile. -/
theorem powerProfile_square_lintegral {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (powerProfile a ν u ^ 2)) =
      inverseMoment (powerKernelMeasure (a ^ 2)⁻¹ (2 * ν)) 1 := by
  have hb : 0 < (a ^ 2)⁻¹ := by positivity
  have hν2 : 0 < 2 * ν := by positivity
  letI : IsProbabilityMeasure (powerKernelMeasure (a ^ 2)⁻¹ (2 * ν)) :=
    powerKernelMeasure_probability hb hν2
  have hm := laplace_mellin_inverseMoment
    (powerKernelMeasure (a ^ 2)⁻¹ (2 * ν)) (show (0 : ℝ) < 1 by norm_num)
  simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, Real.Gamma_one] at hm
  rw [← hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [positiveLaplace_eq_ofReal_laplace _
    (powerKernelMeasure_nonnegative_support _ _) (powerKernelMeasure_no_atom _ _ _) hu.le,
    powerKernel_laplace hb hν2 hu.le, powerProfile_square hu.le]
  congr 2
  simp only [div_inv_eq_mul]
  ring

/-- This is an if-and-only-if criterion, including the divergent endpoint. -/
theorem powerProfile_square_integrable_iff {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ => powerProfile a ν u ^ 2) (Ioi 0) ↔ (1 : ℝ) / 2 < ν := by
  have hm : AEStronglyMeasurable (fun u : ℝ => powerProfile a ν u ^ 2)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    unfold powerProfile
    fun_prop
  have hn : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), 0 ≤ powerProfile a ν u ^ 2 :=
    Eventually.of_forall fun u => sq_nonneg _
  have he := powerProfile_square_lintegral ha hν
  have hh : (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (powerProfile a ν u ^ 2)) < ∞ ↔
      (1 : ℝ) / 2 < ν := by
    rw [he, powerKernel_inverseMoment_finite_iff (by positivity) (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← hasFiniteIntegral_iff_ofReal hn] at hh
  exact (and_iff_right hm).trans hh

theorem powerProfile_square_lintegral_infinite {a ν : ℝ} (ha : 0 < a)
    (hν : 0 < ν) (hν' : ν ≤ (1 : ℝ) / 2) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (powerProfile a ν u ^ 2)) = ∞ := by
  rw [powerProfile_square_lintegral ha hν,
    powerKernel_inverseMoment_infinite (by positivity) (by positivity) (by linarith)]

/-- Exact real value on the sharp integrability range. -/
theorem powerProfile_square_integral {a ν : ℝ} (ha : 0 < a)
    (hν : (1 : ℝ) / 2 < ν) :
    (∫ u : ℝ in Ioi 0, powerProfile a ν u ^ 2) = 1 / (a ^ 2 * (2 * ν - 1)) := by
  have hν0 : 0 < ν := by linarith
  have hi := (powerProfile_square_integrable_iff ha hν0).mpr hν
  have hp : 0 < 2 * ν - 1 := by linarith
  have hg : Gamma (2 * ν) = (2 * ν - 1) * Gamma (2 * ν - 1) := by
    simpa only [sub_add_cancel] using Gamma_add_one hp.ne'
  have he := powerProfile_square_lintegral ha hν0
  rw [powerKernel_inverseMoment (by positivity) (by positivity) (by linarith)] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => sq_nonneg _)] at he
  have hr : (a ^ 2)⁻¹ ^ (1 : ℝ) * Gamma (2 * ν - 1) / Gamma (2 * ν) =
      1 / (a ^ 2 * (2 * ν - 1)) := by
    rw [Real.rpow_one, hg]
    field_simp [(Gamma_pos_of_pos hp).ne']
  rw [hr] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun u => sq_nonneg _)
    (by positivity)).mp he

theorem powerProfile_qedKappa_massless {a ν : ℝ} (ha : 0 < a)
    (hν : (1 : ℝ) / 2 < ν) (e : ℝ) :
    qedKappa (powerProfile a ν) 0 e = e ^ 2 / (8 * Real.pi ^ 2 * a ^ 2 * (2 * ν - 1)) := by
  rw [qedKappa_massless, powerProfile_square_integral ha hν]
  field_simp

end UV
