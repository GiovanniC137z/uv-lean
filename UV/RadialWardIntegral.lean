import UV.RadialWardBall

/-! A continuous four-dimensional integrand with a uniform first-order
ray expansion has a cubic integral with a quadratic error. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

open Metric

variable {f L : DiracMomentum → ℝ}

theorem all_radii (hf : Continuous f) (hl : Continuous L) {R C : ℝ}
    (hb : ∀ r : ℝ, R ≤ r → ∀ n : UnitVector DiracMomentum,
      |f (r • n.val) - L n.val/r| ≤ C/r^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : DiracMomentum, k ≠ 0 →
      |f k - model L k| ≤ B * (‖k‖^2)⁻¹ := by
  let K := Icc (0:ℝ) R ×ˢ sphere (0:DiracMomentum) 1
  let g := fun p : Ray => p.1^2 * f (base p) - p.1 * L p.2
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hg : Continuous g := by unfold g base; fun_prop
  obtain ⟨D,hd⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max |D| C,(abs_nonneg _).trans (le_max_left _ _),?_⟩
  intro k hk'
  have h := norm_pos_iff.mpr hk'
  let n : UnitVector DiracMomentum := ⟨‖k‖⁻¹ • k,norm_smul_inv_norm hk'⟩
  have he : ‖k‖ • n.val = k := smul_inv_smul₀ h.ne' k
  change |f k - L n.val/‖k‖| ≤ _
  rcases le_total R ‖k‖ with ha | ha
  · have hn := hb _ ha n
    rw [he,div_eq_mul_inv C] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hkK : (‖k‖,n.val) ∈ K := ⟨⟨h.le,ha⟩,by simp [n.property]⟩
  have hd' := hd _ hkK
  change ‖‖k‖^2 * f (‖k‖ • n.val) - ‖k‖*L n.val‖ ≤ D at hd'
  rw [he,Real.norm_eq_abs] at hd'
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),←abs_of_nonneg (sq_nonneg ‖k‖),
    ←abs_mul,show (f k-L n.val/‖k‖)*‖k‖^2 = ‖k‖^2*f k-‖k‖*L n.val by field_simp]
  exact hd'.trans ((le_abs_self _).trans (le_max_left _ _))

theorem integrated_error (hf : Continuous f) (hl : Continuous L)
    {B : ℝ} (hb : ∀ k : DiracMomentum, k ≠ 0 → |f k - model L k| ≤ B * (‖k‖^2)⁻¹)
    {R : ℝ} (hr : 0 < R) :
    IntegrableOn (model L) (ball 0 R) ∧
    |(∫ k in ball (0:DiracMomentum) R, f k) -
      R^3 * (∫ k in ball (0:DiracMomentum) 1, model L k)| ≤
      B * (∫ k in ball (0:DiracMomentum) 1, (‖k‖^2)⁻¹) * R^2 := by
  have hi : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have he : ∀ᵐ k ∂volume.restrict (ball (0:DiracMomentum) R),
      ‖f k - model L k‖ ≤ B * (‖k‖^2)⁻¹ := by
    have hz : ∀ᵐ k : DiracMomentum, k ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hz] with k hk
    exact hb _ hk
  have hm : Measurable (model L) := (hl.measurable.comp
    (measurable_norm.inv.smul measurable_id)).div measurable_norm
  have hg := (inverse_square_integrable R).const_mul B
  have hd : IntegrableOn (fun k => f k - model L k) (ball 0 R) :=
    hg.mono' (hf.measurable.sub hm).aestronglyMeasurable he
  have hj : IntegrableOn (model L) (ball 0 R) := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hi.sub hd
  refine ⟨hj,?_⟩
  have H := norm_integral_le_of_norm_le hg he
  rw [integral_sub hi hj,Real.norm_eq_abs,model_rescale L hr,integral_const_mul,
    inverse_square_rescale hr,←mul_assoc,mul_right_comm B] at H
  exact H

end UV.SectorPlane.RadialWard
