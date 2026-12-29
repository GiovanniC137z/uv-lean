import UV.HeatLinkScoreUnder
import UV.HeatBulkAverage

/-! Translate the finite Gaussian integral along a test direction. Both the constant and the linear insertion retain the quadratic shift factor. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cube n} {W : Ω → ℝ → ℝ} (m : MeasurePreserving X μ (normal n))
  (hv : BoundedLog V) (u : Cube n) (r : ∀ x t, W x t = exp (V (X x + t • u)))

def factor (u : Cube n) (t : ℝ) := amplitude n * exp (-(t^2*quad u)/2)

theorem factor_zero : factor u 0 = amplitude n := by simp [factor]

theorem factor_step (t : ℝ) : HasDerivAt (factor u) (factor u t * (-t*quad u)) t := by
  have a : HasDerivAt (fun y : ℝ => -(y^2*quad u)/2) (-t*quad u) t := by
    convert (((hasDerivAt_id' t).pow 2).mul_const (quad u)).neg.div_const 2 using 1
    norm_num
    ring
  simpa only [factor,mul_assoc] using a.exp.const_mul (amplitude n)

theorem increment (x : Cube n) (t : ℝ) :
    probe u (x+t • u)=probe u x+t*quad u := by
  rw [←pair_scale]
  simp only [probe,Finset.sum_add_distrib,Pi.add_apply,mul_add]

include m hv r

theorem translated_moment (j : ℕ) (t : ℝ) :
    (∫ x,(probe u (X x)+t*quad u)^j*W x t ∂μ) = factor u t * moment V u j t := by
  let f := fun x => (probe u (x+t • u))^j * exp (V (x+t • u))
  have c : Continuous f := by
    have := hv.cont
    have := probe_cont u
    unfold f
    fun_prop
  simp_rw [r,←increment]
  change (∫ x,f (X x) ∂μ)=_
  rw [←integral_map m.measurable.aemeasurable c.aestronglyMeasurable,m.map_eq,
    normal_integral,factor,mul_assoc,moment]
  congr 1
  rw [←integral_const_mul,←integral_add_right_eq_self (fun x => exp (-(t^2*quad u)/2) * inserted V u j t x) (t • u)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have g := quad_gap (x+t • u) u t
  rw [add_sub_cancel_right] at g
  simp only [f,inserted,tilt,exponent]
  rw [mul_assoc,mul_left_comm (exp _),←exp_add,←exp_add]
  congr 2
  linarith only [g]

theorem mass_formula (t : ℝ) :
    (∫ x,W x t ∂μ) = factor u t * Z V u t := by
  simpa only [pow_zero,one_mul,moment,inserted,Z] using translated_moment m hv u r 0 t

theorem at_origin (j : ℕ) :
    testMoment μ (fun x => W x 0) (fun x => probe u (X x)) j = amplitude n * moment V u j 0 := by
  simpa only [testMoment,zero_mul,add_zero,factor_zero] using translated_moment m hv u r j 0


end UV.HeatBulk.Score
