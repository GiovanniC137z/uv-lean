import UV.SquareSoftPolynomial

/-! An explicit mass-uniform error bound from the signed radial coefficient. No exchange of a large-mass word expansion with the soft limit is needed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.SquareMaxwell
open UV.HeatMaxwell
variable {a m x u : ℝ}



theorem rational {y : ℝ} (hx : 0<x) (hy : 0<y) (h : 2*y≤1) :
    |1/(x+y)^2-1/x^2| ≤ 1/x^3 := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ hx.le (by linarith) 2)))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x),mul_le_mul_of_nonneg_left h
    (show 0≤x*y by positivity),show 0<x*y by positivity,sq_nonneg y]

theorem pointwise (hx : 0<x) (hu : 0<u) :
    |heatRadialIntegrand x u-poly (-7) u/x^2|≤poly 7 u/x^3 := by
  rw [factor x hu,show poly (-7) u/(x+heatRadius u)^2-poly (-7) u/x^2=
    poly (-7) u*(1/(x+heatRadius u)^2-1/x^2) by ring,abs_mul,div_eq_mul_one_div (poly 7 u)]
  exact mul_le_mul (unsigned hu) (rational hx (heatRadius_pos hu) (radius_half _))
    (abs_nonneg _) ((abs_nonneg _).trans (unsigned hu))

theorem mass_error (hx : 0<x) :
    |heatMaxwellCoefficient x-3/(1024*π^2*x^2)| ≤ 17/(1024*π^2*x^3) := by
  let b := (24*π^2)⁻¹
  have h (v : ℝ) := poly_integral v
  have e : 3/(1024*π^2*x^2) = b*(∫ u in Ioi 0,poly (-7) u/x^2) := by
    rw [integral_div,(h _).2]
    unfold b
    ring
  have f : 17/(1024*π^2*x^3)=b*(∫ u in Ioi 0,poly 7 u/x^3) := by
    rw [integral_div,(h _).2]
    unfold b
    ring
  rw [heatMaxwellCoefficient,e,f,←mul_sub,abs_mul,abs_of_pos
    (by positivity : 0<(24*π^2)⁻¹),←integral_sub (heatRadialIntegrand_integrable hx)
      ((h _).1.div_const (x^2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((heatRadialIntegrand_integrable hx).sub ((h _).1.div_const _)).abs ((h _).1.div_const _) ?_)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  exact pointwise hx hu

end UV.SquareMaxwell
