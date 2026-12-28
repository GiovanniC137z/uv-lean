import UV.OpticalEndpointShiftCoupling
import UV.OpticalEndpointOutgoing

/-! Two different real coupling strengths in the conserved pairing. Integrating the mismatch computes the exact divided difference of the upper-component transmission. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow
variable {V:ℝ→ℂ}

def across (m T:ℝ) (V:ℝ→ℂ) (r s t:ℝ) :=
  x m (vary V s) t*a m T (vary V r) t + y m (vary V s) t*b m T (vary V r) t
def mixedDensity (m T:ℝ) (V:ℝ→ℂ) (r s t:ℝ) :=
  V t*y m (vary V s) t*a m T (vary V r) t + conj (V t)*x m (vary V s) t*b m T (vary V r) t

theorem across_deriv (m T:ℝ) (v:Continuous V) (r s t:ℝ) :
    HasDerivAt (across m T V r s) (((s-r:ℝ):ℂ)*mixedDensity m T V r s t) t := by
  convert ((dx m (vary_ct v s) t).mul (da m T (vary_ct v r) t)).add
    ((dy m (vary_ct v s) t).mul (db m T (vary_ct v r) t)) using 1
  simp only [mixedDensity,vary,map_mul,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem mixed_ct (m T:ℝ) (v:Continuous V) (r:ℝ) :
    Continuous (Function.uncurry (mixedDensity m T V r)) := by
  have e:=coupling_ct m v
  have h:Continuous (a m T (vary V r)):=continuous_iff_continuousAt.mpr fun t=>
    (da m T (vary_ct v r) t).continuousAt
  have k:Continuous (b m T (vary V r)):=continuous_iff_continuousAt.mpr fun t=>
    (db m T (vary_ct v r) t).continuousAt
  exact (((v.comp continuous_snd).mul e.snd).mul (h.comp continuous_snd)).add
    (((continuous_star.comp (v.comp continuous_snd)).mul e.fst).mul (k.comp continuous_snd))

theorem divided_difference (m T:ℝ) (v:Continuous V) (r s:ℝ) :
    y m (vary V s) T-y m (vary V r) T =
      (s-r) • (∫ t in (0:ℝ)..T,mixedDensity m T V r s t) := by
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (f:=across m T V r s) (f':=fun t=>((s-r:ℝ):ℂ)*mixedDensity m T V r s t)
    (fun t _=>across_deriv m T v r s t)
    ((continuous_const.mul ((mixed_ct m T v r).uncurry_left s)).intervalIntegrable _ _)
  have end0:across m T V r s 0=y m (vary V r) T := by
    rw [←constant_w m T (vary_ct v r) 0]
    simp only [across,wronskian,x_zero _ (vary_ct v s),x_zero _ (vary_ct v r),
      y_zero _ (vary_ct v s),y_zero _ (vary_ct v r)]
  have endT:across m T V r s T=y m (vary V s) T := by
    rw [across,a,b,sub_self,x_zero _ (turn_ct _ (vary_ct v r)),
      y_zero _ (turn_ct _ (vary_ct v r)),mul_zero,mul_one,zero_add]
  rw [intervalIntegral.integral_const_mul,end0,endT] at h
  exact h.symm

theorem vary_y_derivative (m T:ℝ) (v:Continuous V) (r:ℝ) :
    HasDerivAt (fun s=>y m (vary V s) T) (∫ t in (0:ℝ)..T,mixedDensity m T V r r t) r := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have c:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (mixed_ct m T v r) 0 T
  apply (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=r) (s:={r}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e:s≠r:=hs
  rw [slope_def_module,divided_difference m T v r s,inv_smul_smul₀ (sub_ne_zero.mpr e)]

end Flow

end UV.OpticalMoment
