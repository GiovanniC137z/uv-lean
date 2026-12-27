import UV.ZeroRelativeCompare
import UV.ZeroDiscDet
import UV.ChordFinishSmooth

/-! The cost is polynomial in the derivative bound, the inverse
squared width and the size of the deleted modes. The entire
exponential cost stays independent of the sample and frequency. -/

noncomputable section
open MeasureTheory Real UV.HeatLinkMarks UV.BoundedHop UV.WilsonCharge
namespace UV.RelativeSoft.Chord

variable {m : ℝ} (hm : 0 < m)

set_option maxHeartbeats 1100000

include hm in
theorem sensitivity_scale (b : Background) (e : ℝ) :
    sensitivity m b.σ e ≤ sensitivity m 1 e * (b.σ^2)⁻¹ := by
  have h₀ := b.hs.1
  have h₁ := b.hs.2
  have hc : liftCost b.σ 1 ≤ liftCost 1 1 := by
    unfold liftCost
    gcongr
  have hd : b.σ⁻¹ ≤ (b.σ^2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have he (σ : ℝ) (hs : 0 < σ) : |2*Gamma (5/2)/(2*σ)| = |Gamma (5/2)| * σ⁻¹ := by
    rw [show 2*Gamma (5/2)/(2*σ) = Gamma (5/2) * σ⁻¹ by field_simp,
      abs_mul,abs_of_pos (inv_pos.mpr hs)]
  have hL := lift_cost_pos b.σ 1
  unfold sensitivity
  rw [he b.σ h₀,he 1 zero_lt_one,inv_one,mul_one,mul_assoc (64*m⁻¹) (2*|e| *liftCost 1 1 * |Gamma (5/2)|),
    mul_assoc (2*|e| *liftCost 1 1)]
  gcongr

def relativeCost (m e : ℝ) := sensitivity m 1 e + 2 * spinCost m 0 * (2+‖e‖)^15

include hm

theorem relativeCost_nonneg (e : ℝ) : 0 ≤ relativeCost m e := by
  have ha := sensitivity_nonneg hm 1 e
  have hb := spin_pos hm 0
  unfold relativeCost
  positivity

theorem comparison_le (b c : Background) (e : ℝ) {T L : ℝ} (hL : 0 ≤ L)
    (hl : L ≤ T) (hb : b.R ≤ T) (hc : c.R ≤ T) (hs : b.σ = c.σ)
    (ht : (b.σ^2)⁻¹ ≤ T) : comparison m e L b c ≤ relativeCost m e * T^15 := by
  have ht1 := b.hr.trans hb
  have ht0 := zero_le_one.trans ht1
  have hx (a : Background) (hr : a.R ≤ T) (hσ : b.σ = a.σ) :
      spinCost m 0 * scale a ‖e‖ ^ 15 ≤ spinCost m 0 * ((2+‖e‖)*T) ^ 15 := by
    apply mul_le_mul_of_nonneg_left _ (spin_pos hm 0)
    apply pow_le_pow_left₀ (zero_le_one.trans (scale_one a ‖e‖))
    rw [scale,←hσ,norm_norm]
    nlinarith [mul_le_mul_of_nonneg_left ht1 (norm_nonneg e)]
  have hy : sensitivity m b.σ e * L ≤ sensitivity m 1 e * T ^ 15 := by
    have h₁ := sensitivity_nonneg hm 1 e
    refine (mul_le_mul ((sensitivity_scale hm b e).trans
      (mul_le_mul_of_nonneg_left ht h₁)) hl hL (by positivity)).trans ?_
    rw [mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide)) h₁
  exact (add_le_add hy (add_le_add (hx b hb rfl) (hx c hc hs))).trans_eq
    (by unfold relativeCost; ring)

end UV.RelativeSoft.Chord