import UV.SquareSoftError

/-! The actual divided two-mark bubble and contact have the stated large-mass Maxwell correction. The estimate is pointwise in mass and gives a uniform numerical constant. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.SquareMaxwell
open UV.HeatMaxwell
variable {a m x u : ℝ}



open Asymptotics
local instance planeMeasurable : MeasurableSpace UV.SectorPlane.EuclideanPlaneMomentum := borel _
local instance planeBorel : BorelSpace UV.SectorPlane.EuclideanPlaneMomentum := ⟨rfl⟩

def g4 (a : ℝ) := ((16*π*a^2)^2)⁻¹
def error (m a : ℝ) := heatTransverseSoftCoefficient m a - 3*g4 a/(4*m^4)

theorem sharp_error (hm : 0<m) (ha : 0<a) :
    |error m a|≤17/(1024*π^2*(m*a)^6) := by
  rw [error,heatTransverseSoftCoefficient_eq_radial hm ha]
  convert mass_error (sq_pos_of_pos (mul_pos hm ha)) using 2
  all_goals first | (unfold g4;ring) | ring

theorem error_order (ha : 0<a) :
    (fun m => error m a) =O[atTop] (fun m : ℝ => (m^6)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (17/(1024*π^2*a^6)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0≤(m^6)⁻¹)]
  refine (sharp_error hm ha).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem square_response (hm : 0<m) (ha : 0<a) (e : ℝ) {readout : ℝ → ℝ}
    (hh : Tendsto readout (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun t : ℝ => e^2*((4/(2*π)^4)*(∫ k, heatWidthNativeResponse m a k t)*readout t)/t^2)
      (𝓝[≠] 0) (𝓝 (e^2*(3*g4 a/(4*m^4)+error m a))) ∧
    |error m a| ≤ 17/(1024*π^2*(m*a)^6) ∧ 0 < heatTransverseSoftCoefficient m a := by
  obtain ⟨h,hp⟩ := heat_width_divided_limit hm ha hh
  refine ⟨?_,sharp_error hm ha,hp⟩
  simp only [error,add_sub_cancel,mul_div_assoc (e^2)]
  exact h.const_mul _

end UV.SquareMaxwell
