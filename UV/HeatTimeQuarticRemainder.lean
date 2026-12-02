import UV.ReflectionPositivity
import Mathlib.Analysis.Asymptotics.Lemmas

/-! The source's explicit O(u^4) covariance expansion and O(epsilon^4)
Hankel determinant expansion, with a genuine fourth-moment error bound. -/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace UV

set_option maxHeartbeats 1000000

theorem cos_quadratic_global_remainder (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2)| ≤ 3 * v ^ 4 := by
  by_cases hv : |v| ≤ 1
  · have h := Real.cos_bound hv
    rw [show |v| ^ 4 = v ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at h
    nlinarith [show 0 ≤ v ^ 4 by positivity]
  · have hv1 : 1 ≤ |v| := (lt_of_not_ge hv).le
    have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v]
    have hpoly : |1 - v ^ 2 / 2| ≤ 1 + v ^ 2 / 2 := by
      have h := abs_sub (1 : ℝ) (v ^ 2 / 2)
      simpa only [abs_one, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 / 2)] using h
    have h := (abs_sub (Real.cos v) (1 - v ^ 2 / 2)).trans
      (add_le_add (Real.abs_cos_le_one v) hpoly)
    nlinarith [sq_nonneg (v ^ 2 - 1)]

def heatTimeFourthBudget (t ω : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * 3 * ∫ p : ℝ, p ^ 4 * heatTimeWeight t ω p

theorem heatTimeFourthBudget_nonneg {t ω : ℝ} (hω : 0 < ω) :
    0 ≤ heatTimeFourthBudget t ω := by
  unfold heatTimeFourthBudget
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro p
  exact mul_nonneg (by positivity) (heatTimeWeight_pos hω).le

theorem heatTimeCovariance_quartic_bound {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) (u : ℝ) :
    |heatTimeCovariance t ω u - heatTimeCovariance t ω 0 -
      heatTimeSecond t ω 0 * u ^ 2 / 2| ≤ heatTimeFourthBudget t ω * u ^ 4 := by
  have hi0 : Integrable (heatTimeWeight t ω) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hω 0
  have hi2 : Integrable (fun p : ℝ => p ^ 2 * heatTimeWeight t ω p) := by
    simpa only [sq_abs] using heatTimeWeight_moment_integrable ht hω 2
  have hi4 : Integrable (fun p : ℝ => p ^ 4 * heatTimeWeight t ω p) := by
    have he (p : ℝ) : |p| ^ 4 = p ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    simpa only [he] using heatTimeWeight_moment_integrable ht hω 4
  have herror : heatTimeCovariance t ω u - heatTimeCovariance t ω 0 -
      heatTimeSecond t ω 0 * u ^ 2 / 2 =
      (2 * Real.pi)⁻¹ * ∫ p : ℝ,
        (Real.cos (p * u) - (1 - (p * u) ^ 2 / 2)) * heatTimeWeight t ω p := by
    unfold heatTimeCovariance heatTimeSecond
    simp only [mul_zero, Real.cos_zero, one_mul, mul_one, neg_mul, integral_neg]
    rw [show (2 * Real.pi)⁻¹ * (∫ (p : ℝ), Real.cos (p * u) * heatTimeWeight t ω p) -
      (2 * Real.pi)⁻¹ * (∫ (p : ℝ), heatTimeWeight t ω p) -
        (2 * Real.pi)⁻¹ * (-(∫ p : ℝ, p ^ 2 * heatTimeWeight t ω p)) * u ^ 2 / 2 =
      (2 * Real.pi)⁻¹ * ((∫ p : ℝ, Real.cos (p * u) * heatTimeWeight t ω p) -
        (∫ p : ℝ, heatTimeWeight t ω p) +
          (u ^ 2 / 2) * ∫ p : ℝ, p ^ 2 * heatTimeWeight t ω p) by ring]
    rw [← integral_const_mul, ← integral_sub (heatTimeCos_integrable ht hω u) hi0]
    have hadd := integral_add ((heatTimeCos_integrable ht hω u).sub hi0) (hi2.const_mul (u ^ 2 / 2))
    simp only [Pi.sub_apply] at hadd
    rw [← hadd]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by ring)
  have hb : |∫ p : ℝ,
      (Real.cos (p * u) - (1 - (p * u) ^ 2 / 2)) * heatTimeWeight t ω p| ≤
      3 * u ^ 4 * ∫ p : ℝ, p ^ 4 * heatTimeWeight t ω p := by
    have hh := norm_integral_le_of_norm_le
      (f := fun p : ℝ => (Real.cos (p * u) - (1 - (p * u) ^ 2 / 2)) * heatTimeWeight t ω p)
      (hi4.const_mul (3 * u ^ 4))
      (Eventually.of_forall (fun p : ℝ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatTimeWeight_pos hω)]
        exact (mul_le_mul_of_nonneg_right (cos_quadratic_global_remainder (p * u))
          (heatTimeWeight_pos (t := t) (p := p) hω).le).trans_eq (by ring)))
    rw [integral_const_mul] at hh
    exact hh
  rw [herror, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
    unfold heatTimeFourthBudget
    ring)

theorem heatTimeCovariance_quartic_expansion {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) :
    (fun u : ℝ => heatTimeCovariance t ω u - heatTimeCovariance t ω 0 -
      heatTimeSecond t ω 0 * u ^ 2 / 2) =O[𝓝 0] (fun u : ℝ => u ^ 4) := by
  apply IsBigO.of_bound (heatTimeFourthBudget t ω)
  exact Eventually.of_forall (fun u => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ u ^ 4)] using
      heatTimeCovariance_quartic_bound ht hω u)

theorem heatTimeCovariance_scaled_quartic {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) (k : ℝ) :
    (fun ε : ℝ => heatTimeCovariance t ω (k * ε) -
      (heatTimeCovariance t ω 0 + heatTimeSecond t ω 0 * (k * ε) ^ 2 / 2))
      =O[𝓝 0] (fun ε : ℝ => ε ^ 4) := by
  apply IsBigO.of_bound (heatTimeFourthBudget t ω * k ^ 4)
  exact Eventually.of_forall (fun ε => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
    have h := heatTimeCovariance_quartic_bound ht hω (k * ε)
    convert h using 1 <;> ring)

theorem heatTimeHankelDeterminant_quartic_expansion {t ω : ℝ}
    (ht : 0 < t) (hω : 0 < ω) :
    (fun ε : ℝ =>
      heatTimeCovariance t ω (2 * ε) * heatTimeCovariance t ω (4 * ε) -
        heatTimeCovariance t ω (3 * ε) ^ 2 -
          heatTimeCovariance t ω 0 * heatTimeSecond t ω 0 * ε ^ 2)
      =O[𝓝 0] (fun ε : ℝ => ε ^ 4) := by
  let C := heatTimeCovariance t ω
  let P := fun k ε : ℝ => C 0 + heatTimeSecond t ω 0 * (k * ε) ^ 2 / 2
  let R := fun k ε : ℝ => C (k * ε) - P k ε
  have hR (k : ℝ) : R k =O[𝓝 0] (fun ε : ℝ => ε ^ 4) :=
    heatTimeCovariance_scaled_quartic ht hω k
  have hc : Continuous C := continuous_iff_continuousAt.mpr
    (fun u => (heatTimeCovariance_hasDerivAt ht hω u).continuousAt)
  have hc4 : (fun ε : ℝ => C (4 * ε)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    ((hc.comp (continuous_const.mul continuous_id)).continuousAt.tendsto).isBigO_one ℝ
  have hp (k : ℝ) : Continuous (P k) := by
    dsimp only [P]
    exact continuous_const.add ((continuous_const.mul
      ((continuous_const.mul continuous_id).pow 2)).div_const 2)
  have hp2 : P 2 =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    ((hp 2).tendsto 0).isBigO_one ℝ
  have hcp3 : (fun ε : ℝ => C (3 * ε) + P 3 ε) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (((hc.comp (continuous_const.mul continuous_id)).add (hp 3)).tendsto 0).isBigO_one ℝ
  have hbase : (fun ε : ℝ => -(17 / 4 : ℝ) * (heatTimeSecond t ω 0) ^ 2 * ε ^ 4)
      =O[𝓝 0] (fun ε : ℝ => ε ^ 4) := isBigO_const_mul_self _ _ _
  have h1 := (hR 2).mul hc4
  have h2 := hp2.mul (hR 4)
  have h3 := (hR 3).mul hcp3
  simp only [mul_one, one_mul] at h1 h2 h3
  have h := (h1.add h2).sub h3
  have hh := h.add hbase
  convert hh using 1
  funext ε
  dsimp [R, P, C]
  ring

end UV
