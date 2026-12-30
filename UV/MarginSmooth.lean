import UV.CompletionWeightedRadialMomentStep
import UV.CompletionWeightedRadialTrialBound

/-! Smooth tests of the weak ground equation. The truncation scale disappears before the final estimate. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.RadialMargin
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.WeightedRadial UV.WeightedRadialSource UV.WeightedRadialCurvatureSource
local notation "μ" => radialMeasure
variable {r q A B δ ε E z : ℝ}


def W (δ B ε r : ℝ) := exp (δ*B/2/(r^2+ε))
def V (δ B ε r : ℝ) := -(δ*B*r/(r^2+ε)^2)*W δ B ε r
def rate (δ B : ℝ) := (1-δ^2)*B^2

theorem Wc (h : 0<ε) (δ B : ℝ) : Continuous (W δ B ε) :=
  (continuous_const.div (by fun_prop) (fun r => by positivity)).rexp

theorem Vc (h : 0<ε) (δ B : ℝ) : Continuous (V δ B ε) :=
  ((Continuous.div (by fun_prop) (by fun_prop) (fun r => by positivity)).neg).mul (Wc h δ B)

theorem dW (h : 0<ε) (δ B r : ℝ) : HasDerivAt (W δ B ε) (V δ B ε r) r := by
  apply (((hasDerivAt_const r (δ*B/2)).fun_div (((hasDerivAt_id' r).pow 2).add_const ε)
    (by change r^2+ε≠0;positivity)).exp).congr_deriv
  unfold V W
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem Wsquared (δ B ε r : ℝ) : W δ B ε r^2=exp (δ*B/(r^2+ε)) := by
  rw [W,←exp_nat_mul]
  push_cast
  ring_nf

theorem derivative_cost (h : 0<ε) (hr : 0<r) (δ B : ℝ) :
    V δ B ε r^2 ≤ δ^2 * (B^2 * (r^6)⁻¹) * W δ B ε r^2 := by
  rw [V,mul_pow,neg_sq,div_pow,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (δ^2*B^2*r^2)/((r^2)^2)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          (le_add_of_nonneg_right h.le) 2) 2)
    _ = _ := by field_simp

theorem point (h : 0<ε) (hr : 0<r) (hd : 0<δ) (hd' : δ<1)
    (hb : 0<B) (he : 0<E) (hz : 0<z) (heq : 2*E*z^3=rate δ B) :
    2*E*W δ B ε r^2 ≤
      B^2*(r^6)⁻¹*W δ B ε r^2 - V δ B ε r^2 + 2*E*exp (δ*B/z) := by
  have hnn : 0<rate δ B := by unfold rate;exact mul_pos (by nlinarith) (by positivity)
  have hi : rate δ B*(r^6)⁻¹ * W δ B ε r^2 ≤
      B^2*(r^6)⁻¹ * W δ B ε r^2 - V δ B ε r^2 := by
    unfold rate
    linarith only [derivative_cost h hr δ B]
  rcases le_total (r^2) z with hl|hl
  · have hh : 2*E≤rate δ B*(r^6)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),←heq,
        show r^6=(r^2)^3 by ring]
      gcongr
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans
      (hi.trans (le_add_of_nonneg_right (by positivity)))
  have ht : W δ B ε r^2≤exp (δ*B/z) := by
    rw [Wsquared]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) hz
      (hl.trans (le_add_of_nonneg_right h.le)))
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0≤2*E)).trans
    (le_add_of_nonneg_left (le_trans (by positivity) hi))

end UV.RadialMargin
