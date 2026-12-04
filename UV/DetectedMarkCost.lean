import UV.GeneralRadialGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-! A single detected component on the Euclidean plane, with the three blind
components integrated against the square of the massive denominator. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV.DetectedMark

abbrev Transverse := EuclideanSpace ℝ (Fin 3)

private theorem unit_radial_integral :
    (∫ r : ℝ in Ioi 0, r ^ 2 / (1 + r ^ 2) ^ 2) = π / 4 := by
  let F := fun r : ℝ => (arctan r - r / (1 + r ^ 2)) / 2
  have hD (x : ℝ) : HasDerivAt F (x ^ 2 / (1 + x ^ 2) ^ 2) x := by
    have hp : 0 < 1 + x ^ 2 := by positivity
    convert ((Real.hasDerivAt_arctan x).sub ((hasDerivAt_id x).div
      (((hasDerivAt_id x).pow 2).const_add 1) hp.ne')).div_const 2 using 1
    simp [id_eq]
    field_simp
    ring
  have hfrac : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x : ℝ => x⁻¹)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← one_div, div_le_div_iff₀ (by positivity) hx]
      nlinarith
    · exact tendsto_inv_atTop_zero
  have hlim := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).sub hfrac).div_const 2
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => hD x)
    (fun x _ => by positivity) hlim
  simp [F] at h
  linarith

/-- The blind three-dimensional fiber has its exact Lebesgue normalization. -/
theorem transverse_integral {c : ℝ} (hc : 0 < c) :
    (∫ v : Transverse, 1 / (c + ‖v‖ ^ 2) ^ 2) = π ^ 2 / √c := by
  let a := √c
  have ha : 0 < a := Real.sqrt_pos.mpr hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  let f := fun r : ℝ => r ^ 2 / (c + r ^ 2) ^ 2
  have hs := integral_comp_mul_left_Ioi f 0 ha
  simp only [mul_zero, smul_eq_mul] at hs
  have he (x : ℝ) : f (a * x) = (a ^ 2)⁻¹ * (x ^ 2 / (1 + x ^ 2) ^ 2) := by
    dsimp [f]
    rw [← ha2, show a ^ 2 + (a * x) ^ 2 = a ^ 2 * (1 + x ^ 2) by ring]
    field_simp
  simp_rw [he] at hs
  rw [integral_const_mul, unit_radial_integral] at hs
  have hrad : (∫ r : ℝ in Ioi 0, f r) = π / (4 * a) := by
    field_simp at hs ⊢
    nlinarith
  rw [integral_fun_norm_addHaar (E := Transverse) volume (fun r : ℝ => 1 / (c + r ^ 2) ^ 2)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
    mul_one_div, nsmul_eq_mul, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  change (3 : ℝ) * (π * 4 / 3 * (∫ r : ℝ in Ioi 0, f r)) = π ^ 2 / a
  rw [hrad]
  ring

def weight (m : ℕ) (τ u : ℝ) : ℝ := |u| ^ m * exp (-τ * u ^ 2)

def envelope (m : ℕ) (τ : ℝ) (k : ℝ × Transverse) : ℝ :=
  weight m τ k.1 / (1 + k.1 ^ 2 + ‖k.2‖ ^ 2) ^ 2

def cost (m : ℕ) (τ : ℝ) : ℝ := ∫ k : ℝ × Transverse, envelope m τ k

private theorem fiber (m : ℕ) (τ u : ℝ) :
    (∫ v : Transverse, envelope m τ (u, v)) = π ^ 2 * (weight m τ u / √(1 + u ^ 2)) := by
  simp only [envelope, div_eq_mul_one_div (weight m τ u)]
  rw [integral_const_mul, transverse_integral (by positivity)]
  ring

private theorem marginal_integrable (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun u : ℝ => weight m τ u / √(1 + u ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hτ (s := (m : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)).norm
  apply h.mono'
  · exact (by unfold weight; fun_prop : Measurable (fun u : ℝ => weight m τ u / √(1 + u ^ 2))).aestronglyMeasurable
  · filter_upwards with u
    have hs : 1 ≤ √(1 + u ^ 2) := (Real.one_le_sqrt).mpr (by nlinarith [sq_nonneg u])
    simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _),
      weight, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
    exact div_le_self (by positivity) hs

/-- At every strictly positive depth the full four-variable envelope is integrable. -/
theorem envelope_integrable (m : ℕ) {τ : ℝ} (hτ : 0 < τ) : Integrable (envelope m τ) := by
  have hn (k : ℝ × Transverse) : 0 ≤ envelope m τ k := by unfold envelope weight; positivity
  have hm : Measurable (envelope m τ) := by unfold envelope weight; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with u
    have ht := transverse_integral (show 0 < 1 + u ^ 2 by positivity)
    have hi := Integrable.of_integral_ne_zero (ht.trans_ne (by positivity : π ^ 2 / √(1 + u ^ 2) ≠ 0))
    simpa only [envelope, ← mul_div_assoc, mul_one] using hi.const_mul (weight m τ u)
  · simpa only [Real.norm_of_nonneg (hn _), fiber] using
      (marginal_integrable m hτ).const_mul (π ^ 2)

/-- Equation eq:uvpeN-mark-cost for the original positive four-dimensional integral. -/
theorem cost_eq_line (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    cost m τ = π ^ 2 * ∫ u : ℝ, weight m τ u / √(1 + u ^ 2) := by
  rw [cost, Measure.volume_eq_prod, integral_prod _ (envelope_integrable m hτ)]
  simp_rw [fiber]
  rw [integral_const_mul]

/-- The positive ray uses the ordinary Euclidean component u, with both signs counted. -/
theorem cost_eq_ray (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    cost m τ = 2 * π ^ 2 * ∫ u : ℝ in Ioi 0, u ^ m * exp (-τ * u ^ 2) / √(1 + u ^ 2) := by
  rw [cost_eq_line m hτ]
  have he := integral_comp_abs (f := fun u : ℝ => u ^ m * exp (-τ * u ^ 2) / √(1 + u ^ 2))
  simp only [sq_abs] at he
  unfold weight
  rw [he]
  ring

end UV.DetectedMark
