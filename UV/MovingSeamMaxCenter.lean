import UV.MovingSeamMaxSmall

/-! Centering reduces variance. The fourth power of the mean and the fourth centered moment are controlled by the fourth moment about any fixed level. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℝ}

theorem avg_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : (∫ _, c ∂μ) = c := by
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem Small.square_decomposition (h : Small g) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ y, (g y - ∫ x, g x ∂μ)^2 ∂μ) = (∫ y, g y ^ 2 ∂μ) - (∫ x, g x ∂μ)^2 := by
  let c := ∫ x, g x ∂μ
  have he (y : Ω) : (g y - c)^2 = g y ^ 2 - (2*c) * g y + c^2 := by ring
  have hi := (h.pow 2).integrable μ
  have hj := (h.integrable μ).const_mul (2*c)
  change (∫ y, (g y - c)^2 ∂μ) = _
  simp_rw [he]
  rw [integral_add (hi.sub' hj) (integrable_const _),integral_sub hi hj,
    integral_const_mul,avg_const]
  unfold c
  ring

theorem Small.square_mean (h : Small g) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x ^ 2 ∂μ := by
  apply sub_nonneg.mp
  rw [←h.square_decomposition μ]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem Small.fourth_mean (h : Small g) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ x, g x ∂μ)^4 ≤ ∫ x, g x ^ 4 ∂μ := by
  simp_rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (h.square_mean μ) 2).trans ((h.pow 2).square_mean μ)

theorem fourth_sub (x y : ℝ) : (x-y)^4 ≤ 8 * (x^4+y^4) := by
  have h0 : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) h0 2
  linarith only [h1,sq_nonneg (x^2-y^2)]

theorem Small.fourth_centered (h : Small g) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ y, (g y - ∫ x, g x ∂μ)^4 ∂μ) ≤ 16 * ∫ y, g y ^ 4 ∂μ := by
  let c := ∫ x, g x ∂μ
  have ha := ((h.sub (constant c)).pow 4).integrable μ
  have hb := (h.pow 4).integrable μ
  have hh := integral_mono ha ((hb.add'' (integrable_const (c^4))).const_mul 8)
    (fun y => fourth_sub (g y) c)
  rw [integral_const_mul,integral_add hb (integrable_const _),avg_const] at hh
  unfold c at hh
  linarith only [hh,h.fourth_mean μ]

end UV.MovingChargedDepth.Maximal
