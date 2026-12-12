import UV.ChordLocal
import UV.ChordFinishLaw
import UV.ChordFinishDerivative

/-! Averaging a field-dependent response. The common radial margin absorbs
the inverse moments of the Maxwell fields and the determinant's exponential. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open scoped ContDiff Topology
attribute [local instance] Measure.Subtype.measureSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d m : ℝ}

theorem mixed (R : DepthPoint × Ω → ℝ) (hr : ∀ y, 1 ≤ R y) (mr : Measurable R) (p : ℕ)
    (mom : ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint, Integrable (fun X => R (r,X)^p) P ∧
      (∫ X, R (r,X)^p ∂P) ≤ C*(r.val⁻¹)^k) {a D : ℝ} (ha : 0<a) (hd : 0≤D) :
    Integrable (fun y : DepthPoint × Ω =>
      (y.1.val^4 * exp (-a*(y.1.val⁻¹)^3 + D*(y.1.val⁻¹)^2)*(y.1.val⁻¹)^p)*R y^p) (volume.prod P) := by
  obtain ⟨C,k,H⟩ := mom
  let g := fun r : DepthPoint => r.val^4 * exp (-a*(r.val⁻¹)^3 + D*(r.val⁻¹)^2)*(r.val⁻¹)^p
  let M := fun r : DepthPoint => r.val^((4:ℝ)-((p+k:ℕ):ℝ))*exp (-a*(r.val⁻¹)^3 + D*(r.val⁻¹)^2)
  have im : Integrable M := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp
    (relative_chord_radial_margin ha hd (↑(p+k:ℕ)))
  have gm : Measurable g := by unfold g; fun_prop
  apply (integrable_prod_iff ((gm.comp measurable_fst).mul (mr.pow_const p)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun r => (H r).1.const_mul (g r),?_⟩
  apply (im.const_mul C).mono'
  · exact (((gm.comp measurable_fst).mul (mr.pow_const p)).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  refine ae_of_all _ fun r => ?_
  have h : 0 < r.val := r.property.1
  have hg : 0 ≤ g r := by unfold g; positivity
  have e (X : Ω) : ‖g r * R (r,X)^p‖ = g r * R (r,X)^p :=
    Real.norm_of_nonneg (mul_nonneg hg (pow_nonneg (zero_le_one.trans (hr _)) _))
  change ‖∫ X, ‖g r * R (r,X)^p‖ ∂P‖ ≤ C * M r
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [e,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (H r).2 hg).trans_eq
  unfold M g
  rw [Real.rpow_sub h,Real.rpow_natCast,Real.rpow_ofNat,pow_add,div_eq_mul_inv,mul_inv,inv_pow,inv_pow]
  ring

end UV.RelativeSoft.Chord
