import UV.OpticalEndpointVacuum
import UV.OpticalEndpointShiftWronskian
import UV.OpticalEndpointKernel

/-! Exact logarithmic derivative of the normalized diagonal through the two off-diagonal Green entries. The coincident-time identity jumps cancel before integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow
variable {m T:ℝ} {V:ℝ→ℂ}

def response (m T:ℝ) (V:ℝ→ℂ) (r t:ℝ) :=
  -(V t*green m T (vary V r) true false t t +
    conj (V t)*green m T (vary V r) false true t t)

theorem response_formula (hm:0<m) (ht:0<T) (v:Continuous V) (r t:ℝ) :
    response m T V r t*y m (vary V r) T=mixedDensity m T V r r t := by
  have h:=W_ne hm (vary_ct v r) ht.le
  simp only [response,green,le_refl,if_true,future,outgoing,incomingDual,Bool.false_eq_true,
    if_false,mixedDensity]
  field_simp
  ring

def slopeRate (m T:ℝ) (V:ℝ→ℂ) (r:ℝ) := ∫ t in (0:ℝ)..T,response m T V r t

theorem coupling_derivative (hm:0<m) (ht:0<T) (v:Continuous V) (r:ℝ) :
    HasDerivAt (fun s=>diagonal m (vary V s) T)
      (diagonal m (vary V r) T*slopeRate m T V r) r := by
  have a:=vary_y_derivative m T v r
  simp_rw [←response_formula hm ht v r] at a
  rw [intervalIntegral.integral_mul_const] at a
  unfold diagonal slopeRate
  convert a.const_mul (exp (-(m*T)):ℂ) using 1
  ring

theorem free_value (m T:ℝ) :
    diagonal m (fun _=>0) T=1 := by
  have c:Continuous (fun _:ℝ=>(0:ℂ)):=continuous_const
  have e (t:ℝ) : HasDerivAt (diagonal m (fun _=>0)) 0 t := by
    have d:=(((hasDerivAt_id' t).const_mul m).neg.exp).ofReal_comp
    convert d.mul (dy m c t) using 1
    simp only [map_zero,zero_mul,zero_add,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_one]
    ring
  have h:=is_const_of_deriv_eq_zero (fun t=>(e t).differentiableAt) (fun t=>(e t).deriv) T 0
  simpa [diagonal,y_zero _ c] using h

end Flow

end UV.OpticalMoment
