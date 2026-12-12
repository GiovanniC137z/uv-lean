import UV.RadialWardRay

/-! A direction-independent inverse-square bound for the error in
the leading longitudinal trace, including zero auxiliary mass. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

namespace Compact

/-- A single constant and a single starting radius work for all unit
directions and every vertex satisfying the stated Ward identity. -/
theorem uniform_remainder (a M e : ℝ) {m : ℝ} (hm : 0 < m)
    {P : DiracMomentum} (hP : P ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      ∀ G, DressedWardCompatible a M m G →
      |(combined G a M m e P (r • n.val)).re - leading a e P n.val / r| ≤ C/r^2 := by
  have hp := norm_pos_iff.mpr hP
  let K := Icc (0:ℝ) (4*‖P‖)⁻¹ ×ˢ Icc (-‖P‖) ‖P‖
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  let f := trace a M m e ‖P‖
  have hs : ∀ z ∈ K, ContDiffAt ℝ 1 f z := by
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx,hx'⟩
    have hb := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 4*‖P‖)
    rw [inv_mul_cancel₀ (by positivity)] at hb
    apply smooth
    · unfold out
      dsimp at *
      nlinarith [mul_le_mul_of_nonneg_right hx ht, sq_nonneg (t*‖P‖)]
    · unfold out
      dsimp at *
      nlinarith [mul_le_mul_of_nonneg_right hx' ht, sq_nonneg (t*‖P‖)]
  have hd : ContinuousOn (fderiv ℝ f) K := fun z hz =>
    ((hs z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd
  refine ⟨|C|,abs_nonneg _,fun r hr n G hw => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx : ⟪n.val,P⟫ ∈ Icc (-‖P‖) ‖P‖ := by
    simpa [n.property] using abs_le.mp (abs_real_inner_le_norm n.val P)
  have h₀ : (0,⟪n.val,P⟫) ∈ K := ⟨⟨le_rfl, by positivity⟩,hx⟩
  have ht : (r⁻¹,⟪n.val,P⟫) ∈ K :=
    ⟨⟨by positivity,inv_anti₀ (by positivity) hr⟩,hx⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs z hz).differentiableAt le_rfl)
    (fun z hz => (hC z hz).trans (le_abs_self _)) h₀ ht
  have hdif : |trace a M m e ‖P‖ (r⁻¹,⟪n.val,P⟫) - trace a M m e ‖P‖ (0,⟪n.val,P⟫)| ≤ |C|/r := by
    simpa [f,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr0,div_eq_mul_inv,
      max_eq_left (inv_nonneg.mpr hr0.le)] using h
  rw [trace_ray a M e hm hw hP hr0,trace_zero a M m e P n] at hdif
  rw [←mul_div_cancel_left₀ (combined G a M m e P (r • n.val)).re hr0.ne',
    ←sub_div,abs_div,abs_of_pos hr0,sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hdif hr0.le

end Compact
end UV.SectorPlane.RadialWard
