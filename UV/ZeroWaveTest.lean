import UV.ZeroStanding

/-! Uniform estimates for both centered boundary observables.
The bound only spends a fraction of the decay of the interaction,
even when the two insertions are on the same real standing wave. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

variable {D} {waveNum : ℝ} (F : Standing D waveNum)

structure Centered (K : ℝ) (g : Sample → ℝ) : Prop where
  meas : Measurable g
  integ : Integrable g (commonGaussian 4)
  block : ∀ X, g (mask (blocks (modes F)) X) = g X
  mean : (∫ X, g X ∂commonGaussian 4) = 0
  bound : ∀ r X, X ∈ regularSet →
    attenuation r waveNum ^ 2 * |g X| ≤ K * size r X ^ 2

def centeredSquare (X : Sample) := reading F X ^ 2 - (waveNum^2)⁻¹

theorem first_centered (hl : 1 ≤ waveNum) : Centered F (2*rawCost D) (reading F) := by
  refine ⟨reading_meas F,(reading_mean F).1,reading_mask F,(reading_mean F).2,?_⟩
  intro r X hx
  have hw := attenuation_range r (zero_le_one.trans hl)
  apply (mul_le_mul_of_nonneg_right (show attenuation r waveNum ^ 2 ≤ attenuation r waveNum from
    (sq _).le.trans (mul_le_of_le_one_right hw.1.le hw.2))
    (abs_nonneg _)).trans
  exact (reading_bound F r hx).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (size_one r X) (by decide)) (mul_nonneg zero_le_two (rawCost_nonneg D)))

theorem second_centered (hl : 1 ≤ waveNum) :
    Centered F ((2*rawCost D)^2+1) (centeredSquare F) := by
  have hi := (reading_square F).1
  refine ⟨((reading_meas F).pow_const 2).sub measurable_const,
    hi.sub (integrable_const _),fun X => ?_,?_,?_⟩
  · rw [centeredSquare,reading_mask]; rfl
  · unfold centeredSquare
    rw [integral_sub hi (integrable_const _),(reading_square F).2,integral_const]
    simp
  intro r X hx
  have hw := attenuation_range r (zero_le_one.trans hl)
  have h₁ := pow_le_pow_left₀ (mul_nonneg hw.1.le (abs_nonneg _)) (reading_bound F r hx) 2
  rw [mul_pow,mul_pow (2*rawCost D)] at h₁
  have h₂ : attenuation r waveNum ^ 2 * (waveNum^2)⁻¹ ≤ size r X ^ 2 :=
    (mul_le_one₀ (pow_le_one₀ hw.1.le hw.2 2) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl))).trans (one_le_pow₀ (size_one r X))
  unfold centeredSquare
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans
  rw [mul_add,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (waveNum^2)⁻¹),add_mul,one_mul]
  exact add_le_add h₁ h₂

end UV.RelativeSoft.FlatPhoton