import UV.ExchangeDepthTilt

/-! Shifted inverse estimates from a complete square in the Friedrichs energy coordinate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.lift_coordinates UV.OpticalPairVolume.mul_I_coordinates from UV.NeutralTipComplexTransfer
open private UV.OpticalPairVolume.shiftedRadialInverse UV.OpticalPairVolume.multiplier_shift_inverse from UV.NeutralTipPositiveHeat

theorem green_real (f : RadialL2) :
    radialRealPart (complexNeutralGreen f)=neutralRadialGreenOperator (radialRealPart f) := by
  conv_lhs => rw [←radial_complex_decompose f]
  rw [map_add,map_smul,complex_neutral_green_lift,complex_neutral_green_lift,map_add,
    (UV.OpticalPairVolume.lift_coordinates _).1,(UV.OpticalPairVolume.mul_I_coordinates _).1,
    (UV.OpticalPairVolume.lift_coordinates _).2,neg_zero,add_zero]

theorem tilt_energy (b : ℝ) (g : RealRadialL2) :
    -(b^2*‖tilt b (neutralRadialGreenOperator g)‖^2) ≤
      ⟪tilt b (neutralRadialGreenOperator g),tilt b g⟫_ℝ := by
  let U := neutralVolterra
  let v := U.adjoint g
  let u := U v
  have e : ⟪tilt b u,tilt b g⟫_ℝ =
      ⟪tilt b v,tilt b v⟫_ℝ - (b+b)*⟪tilt b u,tilt b v⟫_ℝ := by
    rw [tilt_pair,tilt_pair,tilt_pair]
    rw [show tilt (b+b) u=U (tilt (b+b) v - (b+b) • tilt (b+b) u) from (tilt_volterra (b+b) v).symm,
      ←U.adjoint_inner_right,inner_sub_left,real_inner_smul_left]
    rfl
  change -(b^2*‖tilt b u‖^2) ≤ ⟪tilt b u,tilt b g⟫_ℝ
  rw [e,real_inner_self_eq_norm_sq]
  have pos := sq_nonneg ‖tilt b v - b • tilt b u‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at pos
  linarith only [pos]

abbrev SpectralOp := RadialL2→L[ℂ]RadialL2
def shifted (a : ℝ) : SpectralOp := UV.OpticalPairVolume.shiftedRadialInverse a

theorem tilt_shift {b a : ℝ} (ha : b^2<a) (f : RadialL2) :
    ‖tilt b (radialRealPart (shifted a f))‖ ≤ (a-b^2)⁻¹ * ‖tilt b (radialRealPart f)‖ := by
  let u := radialRealPart (shifted a f)
  let g := radialRealPart f
  have row : u=neutralRadialGreenOperator (g-a • u) := by
    have e := congrArg (fun B : SpectralOp => radialRealPart (B f))
      (UV.OpticalPairVolume.multiplier_shift_inverse ((sq_nonneg b).trans ha.le))
    change radialRealPart (shifted a f + a • complexNeutralGreen (shifted a f)) =
      radialRealPart (complexNeutralGreen f) at e
    rw [map_add,map_smul,green_real,green_real] at e
    rw [map_sub,map_smul]
    exact eq_sub_of_add_eq e
  have h := tilt_energy b (g-a • u)
  rw [←row,map_sub,map_smul,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  change ‖tilt b u‖ ≤ (a-b^2)⁻¹ * ‖tilt b g‖
  rw [le_inv_mul_iff₀ (sub_pos.mpr ha)]
  rcases (norm_nonneg (tilt b u)).eq_or_lt with z|pos
  · rw [←z,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ pos
  exact le_trans (b:=⟪tilt b u,tilt b g⟫_ℝ) (by linarith only [h]) (real_inner_le_norm ..)

end UV.BandExchange
