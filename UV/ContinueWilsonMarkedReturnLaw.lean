import UV.RevisionJointHeatSelector
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The common normal return in the Wilson comparison. A diffusion with
generator ∂² has variance L on each half of the time interval of length L.
The marked point and the return point use the same depth. -/

noncomputable section

open Real MeasureTheory Set ProbabilityTheory
namespace UV

def wilsonNormalReturnDensity (d L : ℝ) : ℝ :=
  exp (-L) * gaussianPDFReal 0 L.toNNReal d * gaussianPDFReal d L.toNNReal 0

/-- The two genuine transition densities, including their Gaussian
normalizations and the free length weight. -/
theorem wilson_marked_return_density (d : ℝ) {L : ℝ} (hL : 0<L) :
    wilsonNormalReturnDensity d L = (2*π*L)⁻¹ * exp (-L - d^2/L) := by
  simp only [wilsonNormalReturnDensity,gaussianPDFReal_def,Real.coe_toNNReal _ hL.le,
    sub_zero,zero_sub,even_two.neg_pow]
  let C := √(2*π*L)
  have hh : -(d^2)/(2*L) + -(d^2)/(2*L) = -d^2/L := by ring
  have he : exp (-(d^2)/(2*L)) * exp (-(d^2)/(2*L)) = exp (-(d^2)/L) := by rw [←exp_add,hh]
  calc
    _ = C⁻¹^2 * (exp (-L) * (exp (-d^2/(2*L)) * exp (-d^2/(2*L)))) := by dsimp only [C]; ring
    _ = _ := by rw [he,←exp_add,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*π*L),sub_eq_add_neg,neg_div]

private theorem marked_return_selector (d u : ℝ) {L : ℝ} (hL : 0<L) :
    L^u * wilsonNormalReturnDensity d L = (2*π)⁻¹ * RevisionJointHeat.selectorDensity 1 (d^2) u L := by
  rw [wilson_marked_return_density d hL, RevisionJointHeat.selectorDensity, Real.rpow_sub_one hL.ne',one_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,neg_add_rev,sub_eq_add_neg]
  ring

theorem wilson_marked_return_integrable {d : ℝ} (hd : 0<d) (u : ℝ) :
    IntegrableOn (fun L : ℝ => L^u * wilsonNormalReturnDensity d L) (Ioi 0) := by
  apply ((RevisionJointHeat.selectorDensity_integrable zero_lt_one (sq_pos_of_pos hd) u).const_mul ((2*π)⁻¹)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (marked_return_selector d u hL).symm

/-- Includes the full unnormalized mass (u = 0) and every real inverse
moment (u < 0). The normal return is nondegenerate for d > 0. -/
theorem wilson_marked_return_moment {d : ℝ} (hd : 0<d) (u : ℝ) :
    (∫ L in Ioi 0, L^u * wilsonNormalReturnDensity d L) =
      d^u / π * modifiedBesselK u (2*d) := by
  have he : (fun L : ℝ => L^u * wilsonNormalReturnDensity d L) =ᵐ[volume.restrict (Ioi 0)]
      fun L => (2*π)⁻¹ * RevisionJointHeat.selectorDensity 1 (d^2) u L :=
    (ae_restrict_mem measurableSet_Ioi).mono fun L hL => marked_return_selector d u hL
  rw [integral_congr_ae he,integral_const_mul]
  change _ * RevisionJointHeat.selectorZ 1 (d^2) u = _
  rw [RevisionJointHeat.selectorZ_bessel zero_lt_one (sq_pos_of_pos hd),div_one,one_mul,
    Real.sqrt_sq hd.le,← Real.rpow_natCast_mul hd.le]
  norm_cast
  rw [show (2:ℝ)*(u/2)=u by ring]
  ring

theorem wilson_marked_return_mass_pos {d : ℝ} (hd : 0<d) :
    0 < ∫ L in Ioi 0, wilsonNormalReturnDensity d L := by
  have he : (fun L => wilsonNormalReturnDensity d L) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun L => (2*π)⁻¹ * RevisionJointHeat.selectorDensity 1 (d^2) 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    simpa only [Real.rpow_zero,one_mul] using marked_return_selector d 0 hL
  rw [integral_congr_ae he, integral_const_mul]
  exact mul_pos (by positivity) (RevisionJointHeat.selectorZ_pos zero_lt_one (sq_pos_of_pos hd) 0)

end UV
