import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The positive spectral obstruction in `paper/UV.tex`, equation
`eq:spectral-obstruction`. The spectral measure need not have finite total
mass. All primary limits are in `[0, infinity]`, so an infinite integral is
never replaced by the default value of a nonintegrable Bochner integral.
The real-integral corollaries explicitly establish or require integrability.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace UV

/-- The unsubtracted positive spectral covariance, with extended values. -/
def positiveSpectralCovariance (ρ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (1 / (x + s)) ∂ρ

/-- The positive scaled spectral integral. -/
def scaledPositiveSpectralCovariance (ρ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (x / (x + s)) ∂ρ

theorem spectral_ratio_mono {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : 0 ≤ s) : x / (x + s) ≤ y / (y + s) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem spectral_ratio_tendsto_one (s : ℝ) :
    Tendsto (fun x : ℝ => x / (x + s)) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ => x + s) atTop atTop :=
    tendsto_atTop_add_const_right atTop s tendsto_id
  have hsub : Tendsto (fun x : ℝ => 1 - s / (x + s)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hden.const_div_atTop s)
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (-s)] with x hx
  have hne : x + s ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem scaledPositiveSpectralCovariance_eq (ρ : Measure ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    scaledPositiveSpectralCovariance ρ x =
      ENNReal.ofReal x * positiveSpectralCovariance ρ x := by
  unfold scaledPositiveSpectralCovariance positiveSpectralCovariance
  have he (s : ℝ) : x / (x + s) = x * (1 / (x + s)) := by ring
  simp_rw [he, ENNReal.ofReal_mul hx]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem scaledPositiveSpectralCovariance_mono (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    scaledPositiveSpectralCovariance ρ x ≤ scaledPositiveSpectralCovariance ρ y := by
  apply lintegral_mono_ae
  filter_upwards [hp] with s hs
  exact ENNReal.ofReal_le_ofReal (spectral_ratio_mono hx hxy hs)

theorem scaledPositiveSpectralCovariance_le_mass (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) {x : ℝ} (hx : 0 < x) :
    scaledPositiveSpectralCovariance ρ x ≤ ρ univ := by
  calc
    _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hp] with s hs
      apply (ENNReal.ofReal_le_one).2
      apply (div_le_one (by linarith : 0 < x + s)).2
      linarith
    _ = _ := by simp

/-- Monotone convergence on positive integer arguments x, where infinite mass is allowed. -/
theorem scaledPositiveSpectralCovariance_nat_limit (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) :
    Tendsto (fun n : ℕ => scaledPositiveSpectralCovariance ρ ((n : ℝ) + 1))
      atTop (𝓝 (ρ univ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hm (n : ℕ) : AEMeasurable
      (fun s : ℝ => ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 1 + s))) ρ := by
    fun_prop
  have hmono : ∀ᵐ s ∂ρ, Monotone (fun n : ℕ =>
      ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 1 + s))) := by
    filter_upwards [hp] with s hs
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply spectral_ratio_mono (by positivity) _ hs
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hlim : ∀ᵐ s ∂ρ, Tendsto (fun n : ℕ =>
      ENNReal.ofReal (((n : ℝ) + 1) / ((n : ℝ) + 1 + s))) atTop (𝓝 1) := by
    filter_upwards with s
    simpa using ENNReal.tendsto_ofReal ((spectral_ratio_tendsto_one s).comp hnat)
  simpa [scaledPositiveSpectralCovariance] using
    lintegral_tendsto_of_tendsto_of_monotone hm hmono hlim

/-- The full real-variable limit x → ∞ in `eq:spectral-obstruction`, with no finite-mass
hypothesis. The positive spectral mass may equal infinity. -/
theorem scaledPositiveSpectralCovariance_limit (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) :
    Tendsto (scaledPositiveSpectralCovariance ρ) atTop (𝓝 (ρ univ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have he : ∀ᶠ n : ℕ in atTop,
        a < scaledPositiveSpectralCovariance ρ ((n : ℝ) + 1) :=
      (scaledPositiveSpectralCovariance_nat_limit ρ hp).eventually (Ioi_mem_nhds ha)
    obtain ⟨n, hn⟩ := he.exists
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with x hx
    exact hn.trans_le (scaledPositiveSpectralCovariance_mono ρ hp (by positivity) hx)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (scaledPositiveSpectralCovariance_le_mass ρ hp hx).trans_lt hb

/-- A nonzero positive spectral law has a strictly positive, possibly infinite,
scaled ultraviolet limit. This is the literal extended spectral statement. -/
theorem positive_spectral_obstruction (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hne : ρ ≠ 0) :
    0 < ρ univ ∧ Tendsto (fun x : ℝ =>
      ENNReal.ofReal x * positiveSpectralCovariance ρ x) atTop (𝓝 (ρ univ)) := by
  refine ⟨Measure.measure_univ_pos.mpr hne, ?_⟩
  apply (scaledPositiveSpectralCovariance_limit ρ hp).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact scaledPositiveSpectralCovariance_eq ρ hx

/-- Finite spectral mass supplies actual integrability of the Stieltjes kernel. -/
theorem positiveSpectralCovariance_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) {x : ℝ} (hx : 0 < x) :
    Integrable (fun s : ℝ => 1 / (x + s)) ρ := by
  have hm : Measurable (fun s : ℝ => 1 / (x + s)) :=
    measurable_const.div (measurable_const.add measurable_id)
  apply Integrable.mono' (integrable_const (1 / x)) hm.aestronglyMeasurable
  filter_upwards [hp] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (by linarith : 0 < x + s))]
  exact one_div_le_one_div_of_le hx (by linarith)

theorem scaledPositiveSpectralCovariance_real (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) {x : ℝ} (hx : 0 < x)
    (hi : Integrable (fun s : ℝ => 1 / (x + s)) ρ) :
    scaledPositiveSpectralCovariance ρ x =
      ENNReal.ofReal (x * ∫ s : ℝ, 1 / (x + s) ∂ρ) := by
  have hn : ∀ᵐ s ∂ρ, 0 ≤ 1 / (x + s) := by
    filter_upwards [hp] with s hs
    positivity
  rw [scaledPositiveSpectralCovariance_eq ρ hx.le,
    ENNReal.ofReal_mul hx.le, ofReal_integral_eq_lintegral_ofReal hi hn]
  rfl

/-- Real-integral form for finite mass. No nonintegrable totalized integral is used. -/
theorem positive_spectral_mass_limit_finite (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) :
    Tendsto (fun x : ℝ => x * ∫ s : ℝ, 1 / (x + s) ∂ρ)
      atTop (𝓝 ((ρ univ).toReal)) := by
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top ρ univ)).comp
    (scaledPositiveSpectralCovariance_limit ρ hp)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (scaledPositiveSpectralCovariance ρ x).toReal = _
  rw [scaledPositiveSpectralCovariance_real ρ hp hx
    (positiveSpectralCovariance_integrable ρ hp hx)]
  apply ENNReal.toReal_ofReal
  apply mul_nonneg hx.le
  apply integral_nonneg_of_ae
  filter_upwards [hp] with s hs
  positivity

/-- If the unsubtracted real covariance exists at each positive spectral argument x but
its spectral measure has infinite mass, its scaled real covariance tends to
positive infinity. -/
theorem positive_spectral_mass_limit_infinite (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hmass : ρ univ = ∞)
    (hi : ∀ x : ℝ, 0 < x → Integrable (fun s : ℝ => 1 / (x + s)) ρ) :
    Tendsto (fun x : ℝ => x * ∫ s : ℝ, 1 / (x + s) ∂ρ) atTop atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.1
  have hlim := scaledPositiveSpectralCovariance_limit ρ hp
  rw [hmass] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact scaledPositiveSpectralCovariance_real ρ hp hx (hi x hx)

/-- A radial damper tending to zero cannot be an unsubtracted nonzero positive
physical spectral covariance. No rate of decay or finite total mass is assumed. -/
theorem no_positive_spectral_representation_of_damping (ρ : Measure ℝ)
    (hp : ∀ᵐ s ∂ρ, 0 ≤ s) (hne : ρ ≠ 0)
    (F : ℝ → ℝ) (hF : Tendsto F atTop (𝓝 0)) (m : ℝ) :
    ¬ (∀ x : ℝ, 0 < x →
      positiveSpectralCovariance ρ x = ENNReal.ofReal (F x / (x + m ^ 2))) := by
  intro hrep
  have hreal : Tendsto (fun x : ℝ => F x * (x / (x + m ^ 2))) atTop (𝓝 0) := by
    simpa using hF.mul (spectral_ratio_tendsto_one (m ^ 2))
  have hzero : Tendsto (scaledPositiveSpectralCovariance ρ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hreal
    simp only [ENNReal.ofReal_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [scaledPositiveSpectralCovariance_eq ρ hx.le, hrep x hx,
      ← ENNReal.ofReal_mul hx.le]
    congr 1
    ring
  have hmass : ρ univ = 0 :=
    tendsto_nhds_unique (scaledPositiveSpectralCovariance_limit ρ hp) hzero
  exact hne (Measure.measure_univ_eq_zero.mp hmass)

end UV
