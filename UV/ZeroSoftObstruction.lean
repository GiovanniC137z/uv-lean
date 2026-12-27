import UV.ZeroBareSource
import UV.ZeroContactTrace
import UV.ZeroTwoSlots
import UV.ZeroRaySupremum

/-! A common-depth obstruction after one-loop matching (UV.tex,
10105–10151). The charge order is fixed at four. The normalization
factor z is one for the unscaled phase. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter UV.RelativeSoft
open scoped Topology
namespace UV.MarkedRay

def bareFour (μ : Measure Depth) (κ α m z R : ℝ) (j : Fin 4) :=
  sourceProper μ 4 κ α m z R (softRayIndex j / R)

theorem growth_on_one_ray (p : ℝ → Fin 4 → ℝ) {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun R => R⁻¹^2 * ∑ j, softRayWeight j * p R j) atTop (𝓝 a)) :
    ∃ j, ∃ᶠ n : ℕ in atTop, a / 16 * (n:ℝ)^2 < |p n j| := by
  have ht := (h.comp tendsto_natCast_atTop_atTop).eventually_const_lt
    (show a/2 < a by linarith)
  by_contra hno
  have hb (j : Fin 4) : ∀ᶠ n : ℕ in atTop, |p n j| ≤ a / 16 * (n:ℝ)^2 :=
    (not_frequently.mp (fun h => hno ⟨j,h⟩)).mono fun _ h => le_of_not_gt h
  obtain ⟨n,hn,hg,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.and (eventually_all.mpr hb))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∑ j, softRayWeight j * p n j) ≤ 8 * (a / 16 * (n:ℝ)^2) := calc
    _ ≤ |∑ j, softRayWeight j * p n j| := le_abs_self _
    _ ≤ ∑ j, |softRayWeight j * p n j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |softRayWeight j| * (a / 16 * (n:ℝ)^2) :=
      Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,softRay_absolute_weights]
  have hs := mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ)⁻¹)
  rw [show (n:ℝ)⁻¹^2 * (8 * (a / 16 * (n:ℝ)^2)) = a / 2 by field_simp; ring] at hs
  exact (not_lt_of_ge hs) hg

variable (μ : Measure Depth) [IsProbabilityMeasure μ] {κ α m z : ℝ}

theorem soft_variance (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ n : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ n) μ)
    (htip : ChargesDepthTip μ) (hz : z ≠ 0) :
    let K := commonDepthContinuumCoeff κ α m z
    let a := (25:ℝ) / 48 * variance K μ
    Tendsto (fun R : ℝ => R⁻¹^2 * ∑ j, softRayWeight j * bareFour μ κ α m z R j)
      atTop (𝓝 a) ∧ 0 < a ∧
      (∀ R₀ C : ℝ, ∃ R ≥ R₀, 1 ≤ R ∧ ∃ j, C < |bareFour μ κ α m z R j|) ∧
      ∃ j, ∃ᶠ n : ℕ in atTop, a / 16 * (n:ℝ)^2 < |bareFour μ κ α m z n j| := by
  obtain ⟨hl,hp,hu⟩ := common_depth_obstruction μ hκ hα hm hμ htip hz (le_refl 4)
  exact ⟨hl,hp,hu,growth_on_one_ray (bareFour μ κ α m z) hp hl⟩

theorem matched_mass (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ n : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ n) μ)
    (htip : ChargesDepthTip μ) (hz : z ≠ 0)
    (hmatch : (∫ r, commonDepthContinuumCoeff κ α m z r ∂μ) = 0) :
    let a := (25:ℝ) / 48 * ∫ r, (commonDepthContinuumCoeff κ α m z r)^2 ∂μ
    Tendsto (fun R : ℝ => R⁻¹^2 * ∑ j, softRayWeight j * bareFour μ κ α m z R j)
      atTop (𝓝 a) ∧ 0 < a ∧
      ∃ j, ∃ᶠ n : ℕ in atTop, a / 16 * (n:ℝ)^2 < |bareFour μ κ α m z n j| := by
  obtain ⟨_,_,_,_,hk⟩ := sampledRay_L2 hκ hα hm hμ z
  obtain ⟨hl,hp,_,hg⟩ := soft_variance μ hκ hα hm hμ htip hz
  rw [variance_eq_sub hk,hmatch,zero_pow (by decide : 2 ≠ 0),sub_zero] at hl hp hg
  exact ⟨hl,hp,hg⟩

end UV.MarkedRay