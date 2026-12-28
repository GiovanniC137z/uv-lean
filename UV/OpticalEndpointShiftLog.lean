import UV.OpticalEndpointShiftVariation

/-! The coupling integral recovers the onsite-relative vacuum exactly, without selecting a logarithm of a complex number. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow
variable {m T:ℝ} {V:ℝ→ℂ}

theorem vary_reverse (T:ℝ) (V:ℝ→ℂ) (r:ℝ) :
    turn T (vary V r)=vary (turn T V) r := by
  ext1 t
  simp [turn,vary]

theorem response_ct (hm:0<m) (ht:0<T) (v:Continuous V) :
    Continuous (Function.uncurry (response m T V)) := by
  have a:=coupling_ct m v
  have b:Continuous (fun p:ℝ × ℝ=>series m (turn T (vary V p.1)) (T-p.2)) := by
    simp only [vary_reverse]
    exact (coupling_ct m (turn_ct T v)).comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  have c:Continuous (fun p:ℝ × ℝ=>mixedDensity m T V p.1 p.1 p.2) :=
    (((v.comp continuous_snd).mul a.snd).mul b.fst).add
      (((continuous_star.comp (v.comp continuous_snd)).mul a.fst).mul b.snd)
  have d:Continuous (fun p:ℝ × ℝ=>y m (vary V p.1) T):=
    a.snd.comp (continuous_fst.prodMk continuous_const)
  apply (c.div d (fun p=>W_ne hm (vary_ct v p.1) ht.le)).congr
  intro p
  exact (div_eq_iff (W_ne hm (vary_ct v p.1) ht.le)).mpr (response_formula hm ht v p.1 p.2).symm

theorem rate_ct (hm:0<m) (ht:0<T) (v:Continuous V) : Continuous (slopeRate m T V) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (response_ct hm ht v) _ _

theorem exact_exponential (hm:0<m) (ht:0<T) (v:Continuous V) :
    diagonal m V T=Complex.exp (∫ r in (0:ℝ)..1,slopeRate m T V r) := by
  let L:=fun r=>∫ u in (0:ℝ)..r,slopeRate m T V u
  let F:=fun r=>diagonal m (vary V r) T*Complex.exp (-L r)
  have c:=rate_ct hm ht v
  have d (r:ℝ) : HasDerivAt L (slopeRate m T V r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have a (r:ℝ) : HasDerivAt F 0 r := by
    convert (coupling_derivative hm ht v r).mul (d r).neg.cexp using 1
    ring
  have h:=is_const_of_deriv_eq_zero (fun t=>(a t).differentiableAt) (fun t=>(a t).deriv) 1 0
  have e0:vary V 0=fun _=>0:=by funext t;simp [vary]
  have e1:vary V 1=V:=by funext t;simp [vary]
  simp only [F,e0,e1,free_value,L,intervalIntegral.integral_same,Complex.exp_zero,
    div_one,Complex.exp_neg,←div_eq_mul_inv] at h
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h

end Flow

end UV.OpticalMoment
