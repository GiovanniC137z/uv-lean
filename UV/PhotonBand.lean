import UV.RevisionGaussExchange

/-! Concentration of the measure in squared carrier frequency in the Maxwell band.
Only the two indicated evaluations of the covariance are needed. -/
noncomputable section
open MeasureTheory Set Filter
namespace UV.PhotonBand

def test (u : ℝ) := (u - 1)^2 / ((u+1)*(u+2))

theorem decomposition {u : ℝ} (hu : 0 ≤ u) :
    test u = 1 + 4/(u+1) - 9/(u+2) := by
  unfold test
  field_simp
  ring

theorem outside {u η : ℝ} (hu : 0 ≤ u) (he : 0 < η) (hout : η ≤ |u-1|) :
    η^2/((2+η)*(3+η)) ≤ test u := by
  unfold test
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h (w : ℝ) (hw : 0 ≤ w) :
      η * (u - 1 + w) ≤ |u-1| * (w + η) := by
    nlinarith [le_abs_self (u-1)]
  have a := h 2 (by norm_num)
  have b := h 3 (by norm_num)
  have aa : η*(u+1) ≤ |u-1| *(2+η) := by nlinarith
  have bb : η*(u+2) ≤ |u-1| *(3+η) := by nlinarith
  have ab := mul_le_mul aa bb (by positivity) (by positivity)
  rw [mul_mul_mul_comm η, mul_mul_mul_comm |u-1|, ← sq, ← sq, sq_abs] at ab
  exact ab

variable (ρ : Measure ℝ) [IsFiniteMeasure ρ]

def response (x : ℝ) := ∫ s, (x+s)⁻¹ ∂ρ

theorem spectral_band {δ k η : ℝ} (hk : 0 < k) (he : 0 < η)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hd : 0 ≤ δ) (hw : δ < 1)
    (upper : response ρ (k^2) ≤ 1/((1-δ)*(2*k^2)))
    (lower : 1/((1+δ)*(3*k^2)) ≤ response ρ (2*k^2)) :
    (ρ {s | η ≤ |s/k^2-1|}).toReal ≤ (2+η)*(3+η)/η^2 *
        ((ρ univ).toReal + 2/(1-δ) - 3/(1+δ)) := by
  have hi (x : ℝ) (hx : 0<x) : Integrable (fun s => (x+s)⁻¹) ρ := by
    refine (integrable_const x⁻¹).mono' (by exact (by fun_prop : Measurable (fun s => (x+s)⁻¹)).aestronglyMeasurable) ?_
    filter_upwards [hp] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_anti₀ hx (by linarith)
  let F := fun s : ℝ => 1 + (4*k^2)*(k^2+s)⁻¹ - (9*k^2)*(2*k^2+s)⁻¹
  have hi₁ := (hi (k^2) (by positivity)).const_mul (4*k^2)
  have hi₂ := (hi (2*k^2) (by positivity)).const_mul (9*k^2)
  have hf : Integrable F ρ := ((integrable_const 1).add hi₁).sub hi₂
  have eq (s : ℝ) (hs : 0 ≤ s) : F s = test (s/k^2) := by
    rw [decomposition (by positivity)]
    unfold F
    have ha : s/k^2 + 1 = (k^2+s)/k^2 := by field_simp; ring
    have hb : s/k^2 + 2 = (2*k^2+s)/k^2 := by field_simp; ring
    rw [ha,hb]
    field_simp
  have up : (∫ s, F s ∂ρ) ≤ (ρ univ).toReal + 2/(1-δ) - 3/(1+δ) := by
    unfold F
    rw [integral_sub (f:=fun s => 1 + (4*k^2)*(k^2+s)⁻¹) ((integrable_const 1).add hi₁) hi₂,
      integral_add (integrable_const 1) hi₁, integral_const,smul_eq_mul,mul_one,
      integral_const_mul, integral_const_mul]
    have hpos : 0 < 1-δ := by linarith
    refine sub_le_sub (add_le_add le_rfl ?_) ?_
    · exact (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 4*k^2)).trans_eq
        (by field_simp; ring)
    · exact le_trans (le_of_eq (by field_simp; ring))
        (mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 9*k^2))
  let S := {s : ℝ | η ≤ |s/k^2-1|}
  have m : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  let c := η^2/((2+η)*(3+η))
  have b : (∫ s, S.indicator (fun _ => c) s ∂ρ) ≤ ∫ s, F s ∂ρ := by
    apply integral_mono_ae ((integrable_const _).indicator m) hf
    filter_upwards [hp] with s hs
    rw [eq s hs]
    by_cases h : s ∈ S
    · rw [indicator_of_mem h]
      exact outside (by positivity) he h
    rw [indicator_of_notMem h]
    unfold test
    positivity
  rw [integral_indicator m, setIntegral_const,smul_eq_mul] at b
  rw [← inv_div, le_inv_mul_iff₀ (by positivity : 0 < η^2/((2+η)*(3+η))), mul_comm]
  exact b.trans up

theorem normalized [IsProbabilityMeasure ρ] {δ k η : ℝ} (hk : 0 < k) (he : 0 < η)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hd : 0 ≤ δ) (hw : δ < 1)
    (upper : response ρ (k^2) ≤ 1/((1-δ)*(2*k^2)))
    (lower : 1/((1+δ)*(3*k^2)) ≤ response ρ (2*k^2)) :
    (ρ {s | η ≤ |s/k^2-1|}).toReal ≤ (2+η)*(3+η)/η^2 * ((5*δ-δ^2)/(1-δ^2)) := by
  refine (spectral_band ρ hk he hp hd hw upper lower).trans_eq ?_
  rw [measure_univ, ENNReal.toReal_one, show 1-δ^2=(1-δ)*(1+δ) by ring]
  have h : 0 < 1-δ := by linarith
  field_simp
  ring

end UV.PhotonBand
