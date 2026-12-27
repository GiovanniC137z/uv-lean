import UV.ZeroLaplaceSign

/-! Outside the chord, the single depth-averaged normalization uses
the covariance of the exact weight σ⁻² A(m²σ²) with exp(-m²σ²). -/

noncomputable section
open Filter MeasureTheory Real UV.SectorPlane
namespace UV.OutsideNormalization

open private integral_pos_of_ae_pos integral_product_le_of_same_order width_linear_forms
  measurable_chord_a measurable_chord_b from UV.ContinueRelativeChargeAverage

variable {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

theorem ordered_pair {m u v : ℝ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (h : u ≤ v) :
    (v^2)⁻¹ * chordA (m^2*v^2) ≤ (u^2)⁻¹ * chordA (m^2*u^2) ∧
    exp (-(m^2*v^2)) ≤ exp (-(m^2*u^2)) := by
  have hs := (sq_le_sq₀ hu.le hv.le).mpr h
  have hx := mul_le_mul_of_nonneg_left hs (sq_nonneg m)
  exact ⟨mul_le_mul (inv_anti₀ (sq_pos_of_pos hu) hs) (A_decreasing (by positivity) hx)
    (A_nonneg (by positivity)) (by positivity),exp_le_exp.mpr (neg_le_neg hx)⟩

theorem outside_chain (σ : D → ℝ) (m M : ℝ)
    (hm : 0 < m) (hσ : AEMeasurable σ ν) (hpositive : ∀ᵐ r ∂ν, 0 < σ r)
    (hM : ∀ᵐ r ∂ν, |σ r| ≤ M) (hw : Integrable (fun r => (σ r ^ 2)⁻¹) ν) :
    let x := fun r => m^2 * σ r^2
    let w := fun r => (σ r ^ 2)⁻¹
    let f := fun r => exp (-x r)
    let W := fun r => w r * chordA (x r)
    let c := chordInsidePhaseScale ν σ m
    (∫ r, W r * f r ∂ν) < (∫ r, w r * chordB (x r) ∂ν) ∧
    (∫ r, W r ∂ν) * (∫ r, f r ∂ν) ≤ (∫ r, W r * f r ∂ν) ∧
    c * (∫ r, W r ∂ν) ≤ (∫ r, W r ∂ν) * (∫ r, f r ∂ν) := by
  intro x w f W c
  have hx : AEMeasurable x ν := aemeasurable_const.mul (hσ.pow_const 2)
  have hx₀ (r : D) : 0 ≤ x r := by dsimp [x]; positivity
  have hxp : ∀ᵐ r ∂ν, 0 < x r := by
    filter_upwards [hpositive] with r hr
    dsimp [x]
    positivity
  have hw₀ (r : D) : 0 ≤ w r := by dsimp [w]; positivity
  have hg := chord_depth_charge_integrable ν σ m M hσ hM
  obtain ⟨hf, hcf⟩ := width_linear_forms ν hm hσ hpositive hg
  have hWA : Integrable (fun r => w r * chordA (x r)) ν := by
    refine (hw.const_mul 2).mono'
      (hw.aestronglyMeasurable.mul (measurable_chord_a.comp_aemeasurable hx).aestronglyMeasurable) ?_
    filter_upwards [hxp] with r hr
    rw [norm_mul, Real.norm_of_nonneg (hw₀ r), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (chord_a_norm_le_two hr) (hw₀ r)
  have hWB : Integrable (fun r => w r * chordB (x r)) ν := by
    refine (hw.const_mul 4).mono'
      (hw.aestronglyMeasurable.mul (measurable_chord_b.comp_aemeasurable hx).aestronglyMeasurable) ?_
    filter_upwards [hxp] with r hr
    rw [norm_mul, Real.norm_of_nonneg (hw₀ r), mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (chord_b_norm_le_four hr) (hw₀ r)
  have hWA' : Integrable W ν := hWA
  have hp : ∀ᵐ r ∂ν, 0 ≤ W r := hxp.mono fun r hr => mul_nonneg (hw₀ r) (A_nonneg hr)
  have hprod : Integrable (fun r => W r * f r) ν := by
    refine hWA'.mono' (hWA'.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hp] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg hr (exp_pos _).le)]
    exact mul_le_of_le_one_right hr (exp_le_one_iff.mpr (neg_nonpos.mpr (hx₀ r)))
  refine ⟨?_,?_,?_⟩
  · have hgap := integral_pos_of_ae_pos ν (hWB.sub hprod) (by
      filter_upwards [hxp,hpositive] with r hx' hs
      have hw' : 0 < w r := by dsimp [w]; positivity
      have hl := lt_of_lt_of_le (show 0 < 3*exp (-(7*x r)) by positivity) (radial_gap hx')
      rw [Pi.sub_apply]
      change 0 < w r * chordB (x r) - w r * chordA (x r) * exp (-x r)
      exact (mul_pos hw' hl).trans_eq (by ring))
    change 0 < ∫ r, w r * chordB (x r) - W r * f r ∂ν at hgap
    rwa [integral_sub hWB hprod,sub_pos] at hgap
  · refine integral_product_le_of_same_order ν hWA' hf hprod ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ν)).ae hpositive,
      (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ν)).ae hpositive] with p h₁ h₂
    rcases le_total (σ p.1) (σ p.2) with h|h
    · obtain ⟨ha,hb⟩ := ordered_pair hm h₁ h₂ h
      exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    · obtain ⟨ha,hb⟩ := ordered_pair hm h₂ h₁ h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hcf.le (integral_nonneg_of_ae hp)

end UV.OutsideNormalization