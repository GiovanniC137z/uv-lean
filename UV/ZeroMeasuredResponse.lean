import UV.ZeroRapidAverage

/-! The connected observable uses one denominator for the first
and second moments. Centering the quadratic insertion removes the
free term. We also estimate the first moment, so translation
invariance of the interacting state is unnecessary here. -/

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


variable (μ : Measure DepthPoint) [IsProbabilityMeasure μ] {κ m : ℝ}
  (hμ : RapidDepth μ) (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ)

def measured (κ m s e : ℝ) {waveNum : ℝ} (F : Standing D waveNum) :=
  average D μ κ m s e (fun X => reading F X ^ 2) / partition D μ κ m s e -
    (average D μ κ m s e (reading F) / partition D μ κ m s e)^2

include hμ hκ hm

theorem measured_center {waveNum : ℝ} (F : Standing D waveNum) :
    measured D μ κ m s e F - (waveNum^2)⁻¹ =
      average D μ κ m s e (centeredSquare F) / partition D μ κ m s e -
        (average D μ κ m s e (reading F) / partition D μ κ m s e)^2 := by
  have hi : Integrable (fun y : DepthPoint × Sample => reading F y.2 ^ 2 * gibbs D κ m s e y)
      (μ.prod (commonGaussian 4)) := observable_integrable D μ hμ hκ hm s e (reading_square F).1 id measurable_id
  have hj := gibbs_integrable D μ hμ hκ hm s e
  have hp := partition_pos D μ hμ hκ hm s e
  have he : average D μ κ m s e (centeredSquare F) =
      average D μ κ m s e (fun X => reading F X ^ 2) - (waveNum^2)⁻¹ * partition D μ κ m s e := by
    unfold average partition centeredSquare
    simp_rw [sub_mul]
    rw [integral_sub hi (hj.const_mul _),integral_const_mul]
  rw [measured,he,sub_div,mul_div_cancel_right₀ _ hp.ne']
  ring

theorem measured_power (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {waveNum : ℝ}, 1 ≤ waveNum → ∀ F : Standing D waveNum,
      waveNum^n * |measured D μ κ m s e F - (waveNum^2)⁻¹| ≤ C := by
  have h₁ := mul_nonneg zero_le_two (rawCost_nonneg D)
  have h₂ := add_nonneg (sq_nonneg (2*rawCost D)) zero_le_one
  obtain ⟨A,hA,h⟩ := normalized_rapid D μ hμ hκ hm s e h₂ n
  obtain ⟨B,hB,g⟩ := normalized_rapid D μ hμ hκ hm s e h₁ n
  obtain ⟨P,hP,p⟩ := normalized_rapid D μ hμ hκ hm s e h₁ 0
  refine ⟨A+B*P,by positivity,?_⟩
  intro waveNum hl F
  have hl₀ := zero_le_one.trans hl
  have hq := p hl F _ (first_centered F hl)
  rw [pow_zero,one_mul] at hq
  rw [measured_center D μ hμ hκ hm s e F]
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) (pow_nonneg hl₀ n)).trans
  rw [mul_add,abs_pow,sq |average D μ κ m s e (reading F) / partition D μ κ m s e|,
    ←mul_assoc]
  exact add_le_add (h hl F _ (second_centered F hl))
    (mul_le_mul (g hl F _ (first_centered F hl)) hq (abs_nonneg _) hB)

theorem measured_high_frequency {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ F : Standing D (sqrt (x+a)),
      x^n * |measured D μ κ m s e F - (x+a)⁻¹| ≤ C := by
  obtain ⟨C,hC,h⟩ := measured_power D μ hμ hκ hm s e (2*n)
  refine ⟨C,hC,?_⟩
  intro x hx F
  have hl := hx.trans (le_add_of_nonneg_right ha)
  have hm' := h (one_le_sqrt.mpr hl) F
  rw [pow_mul,sq_sqrt (zero_le_one.trans hl)] at hm'
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hx)
    (le_add_of_nonneg_right ha) n) (abs_nonneg _)).trans hm'

end UV.RelativeSoft.FlatPhoton