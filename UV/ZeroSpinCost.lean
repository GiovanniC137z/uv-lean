import UV.ZeroSpinField

/-! Fixed-volume bounds on an actual open charged column,
with all depth dependence gathered into one random variable. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

def jetFactor (L : ℝ) := rescaledCost D L s + ‖e‖ + 1

theorem jetFactor_pos : 0 < jetFactor D s e L := by
  have h := zero_lt_one.trans_le (rescaledCost_one D L s)
  unfold jetFactor
  positivity

theorem hopScale_bound (y : Draw) :
    hopScale e (rescaled D L s y.1 y.2) ≤ jetFactor D s e L ^ 15 * scalePower 15 y := by
  unfold hopScale scale
  rw [norm_norm,scalePower,←mul_pow]
  apply pow_le_pow_left₀
  · have hb := zero_lt_one.trans_le (rescaled D L s y.1 y.2).hr
    positivity
  change rescaledCost D L s * size y.1 y.2 + ‖e‖ + (Real.sqrt y.1.val ^ 2)⁻¹ ≤ _
  rw [Real.sq_sqrt y.1.property.1.le,jetFactor,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl
    (le_mul_of_one_le_right (norm_nonneg _) (size_one ..))) (size_inv ..)

def preCost (L : ℝ) := L⁻¹ * spinCostOf restSpin *
  (jetFactor D s e L ^ 15 + jetFactor D s 0 L ^ 15)

include hL in
theorem preCost_nonneg : 0 ≤ preCost D s e L := by
  have h₁ := jetFactor_pos (L:=L) D s e
  have h₂ := jetFactor_pos (L:=L) D s 0
  have h₃ := spinCostOf_nonneg restSpin
  unfold preCost
  positivity

theorem spin_decay (y : Draw) (k : TorusMode) :
    ‖spinShift D hL θ s e y (spinTrial D hL k)‖ ≤
      preCost D s e L * scalePower 15 y * normalPacketWeight (L • (D.mom k + θ)) := by
  rw [spinShift,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hL.le,spinTrial]
  apply (mul_le_mul_of_nonneg_left (delta_norm ..) (inv_nonneg.mpr hL.le)).trans
  rw [D.dilate_mom,←smul_add,←mul_assoc,←mul_assoc]
  unfold preCost
  rw [mul_assoc (L⁻¹ * spinCostOf restSpin) _ (scalePower 15 y),add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (hopScale_bound D s e y) (hopScale_bound D s 0 y))
      (mul_nonneg (inv_nonneg.mpr hL.le) (spinCostOf_nonneg _))) (by unfold normalPacketWeight; positivity)

include hL in
theorem packet_four {w : ℝ} (hw : 0 < w) :
    w^4 * normalPacketWeight (L • axis w) ≤ (L^4)⁻¹ := by
  unfold normalPacketWeight
  rw [norm_smul,Real.norm_of_nonneg hL.le,norm_axis,abs_of_pos hw,←div_eq_mul_inv,
    div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),←mul_pow,mul_comm w L]
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 4).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide))

end UV.RelativeSpectrum