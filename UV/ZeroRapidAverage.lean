import UV.ZeroMeasuredMean
import UV.ZeroWaveEstimate

/-! Decay for the weighted average of a centered boundary test.
All constants are uniform in the wave number, the choice of real
quadrature and the transverse unit polarization. -/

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

include hμ hκ hm

set_option maxHeartbeats 1000000

theorem average_rapid {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {waveNum : ℝ}, 1 ≤ waveNum → ∀ F : Standing D waveNum, ∀ g, Centered F K g →
      waveNum^n * |average D μ κ m s e g| ≤ C := by
  obtain ⟨B,A,hB,h⟩ := score_gap D hκ hm s e hK n
  let ν := μ.prod (commonGaussian 4)
  let Y := fun y : DepthPoint × Sample =>
    A * (exp (B/y.1.val^2) * (y.1.val⁻¹)^n * size y.1 y.2 ^ 17)
  have hi : Integrable Y ν := (joint_moment hμ hB n 17).const_mul A
  refine ⟨|∫ y, Y y ∂ν|,abs_nonneg _,?_⟩
  intro waveNum hl F g hg
  obtain ⟨_,he⟩ := centered_subtraction D μ hμ hκ hm s e hg.integ (modes F)
    hg.meas hg.block hg.mean
  rw [he,←abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) n),←abs_mul,←integral_const_mul,
    ←Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  apply norm_integral_le_of_norm_le hi
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ)
    (ν:=commonGaussian 4)).ae regular_ae] with y hy
  rw [Real.norm_eq_abs]
  exact h hl F g hg y.1 y.2 hy

theorem normalized_rapid {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {waveNum : ℝ}, 1 ≤ waveNum → ∀ F : Standing D waveNum, ∀ g, Centered F K g →
      waveNum^n * |average D μ κ m s e g / partition D μ κ m s e| ≤ C := by
  have hp := partition_pos D μ hμ hκ hm s e
  obtain ⟨C,hC,h⟩ := average_rapid D μ hμ hκ hm s e hK n
  refine ⟨C/partition D μ κ m s e,by positivity,?_⟩
  intro waveNum hl F g hg
  rw [abs_div,abs_of_pos hp,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (h hl F g hg) hp.le

end UV.RelativeSoft.FlatPhoton