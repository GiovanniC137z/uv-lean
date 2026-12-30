import UV.AxialOrderIdentity

/-! Sharp form ordering in the real parameter. This controls both the absolute trace and a missing contact in the heat Hessian. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


def surface (d b : ℝ) (f : RealRadialL2) := ∫ r,gap d b r 0*f r ∂μ

theorem mixed_pos (d b : ℝ) (f : RealRadialL2) :
    0≤∫ p, (∫ v,mixed d b f (p,v)) ∂radialMeasure.prod μ := by
  rw [←integral_prod _ (mixed_int d b f),integral_prod_symm _ (mixed_int d b f)]
  apply integral_nonneg
  intro v
  let W := fun r => diff d b v r*f r
  convert mul_self_nonneg (∫ r,W r ∂μ) using 1
  rw [←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [mixed,W]
  ring

theorem order_boundary (d b : ℝ) (f : RealRadialL2) :
    surface d b f ^2 ≤ (|b| - |d|)*(⟪f,shiftedGreen d f⟫_ℝ-⟪f,shiftedGreen b f⟫_ℝ) := by
  have hi : Integrable (fun p => form d f f p-form b f f p) (radialMeasure.prod μ) :=
    (form_int d f f).sub (form_int b f f)
  suffices he : (|b| - |d|)*(⟪f,shiftedGreen d f⟫_ℝ-⟪f,shiftedGreen b f⟫_ℝ)-
      (|b| + |d|)*(∫ p, (∫ v,mixed d b f (p,v)) ∂radialMeasure.prod μ) =
      surface d b f^2 by
    rw [←he]
    exact sub_le_self _ (mul_nonneg (by positivity) (mixed_pos d b f))
  rw [form_pair,form_pair,←integral_sub (form_int d f f) (form_int b f f),
    ←integral_const_mul,←integral_const_mul,
    ←integral_sub (hi.const_mul _) ((mixed_int d b f).integral_prod_left.const_mul _),
    surface,sq,←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [ae_pair] with p hp
  dsimp only [form,mixed]
  rw [integral_mul_const,←sub_mul,←mul_assoc,kernel_order_id d b hp.1 hp.2]
  ring

theorem same (h : |d|=|b|) : shiftedGreen d=shiftedGreen b := by
  by_cases hd : d=0
  · have hb := abs_eq_zero.mp (h.symm.trans (by simp [hd]))
    rw [hd,hb]
  have hb : b≠0 := abs_pos.mp ((abs_pos.mpr hd).trans_eq h)
  simp [shiftedGreen,hd,hb,h]

theorem ordered (h : |d|≤|b|) (f : RealRadialL2) :
    ⟪f,shiftedGreen b f⟫_ℝ≤⟪f,shiftedGreen d f⟫_ℝ := by
  rcases h.eq_or_lt with e|e
  · rw [same e]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (order_boundary d b f)) (sub_pos.mpr e))

end UV.AxialGreen
