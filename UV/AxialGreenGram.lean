import UV.AxialGreenTonelli

/-! Pairing the literal inverse operator with two L² vectors and exchanging all three integrals. -/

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

variable (d : ℝ) (f g : RealRadialL2)

theorem form_pair :
    ⟪f,shiftedGreen d g⟫_ℝ = ∫ p,form d f g p ∂radialMeasure.prod μ := by
  rw [L2.inner_def,integral_prod _ (form_int d f g)]
  apply integral_congr_ae
  filter_upwards [shifted_apply d g] with r hr
  rw [hr,real_inner_comm]
  change f r*(∫ s,K d r s*g s ∂μ)=_
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  unfold form
  ring

theorem green_pair :
    ⟪f,shiftedGreen d g⟫_ℝ = ∫ v, ⟪column d v,f⟫_ℝ * ⟪column d v,g⟫_ℝ := by
  rw [form_pair]
  calc
    _ = ∫ p,triple d f g p ∂(radialMeasure.prod μ).prod volume := by
      rw [integral_prod _ (triple_int d f g)]
      apply integral_congr_ae
      filter_upwards [ae_pair] with p hp
      rw [form,←gram d hp.1 hp.2,←integral_mul_const]
      rfl
    _ = _ := by
      rw [integral_prod_symm _ (triple_int d f g)]
      apply integral_congr_ae
      filter_upwards with v
      rw [pair_formula,pair_formula,←integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with p
      unfold triple
      ring

theorem pair_integrable :
    Integrable (fun v => ⟪column d v,f⟫_ℝ * ⟪column d v,g⟫_ℝ) := by
  apply (triple_int d f g).integral_prod_right.congr
  filter_upwards with v
  rw [pair_formula,pair_formula,←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold triple
  ring

end UV.AxialGreen
