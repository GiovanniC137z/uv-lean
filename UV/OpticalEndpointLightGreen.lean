import UV.OpticalEndpointLightBudget
import UV.ZeroKuboVacOscillator

/-! Factor the continuous-time magnetic covariance in the full white Hilbert space. Distinct real modes are orthogonal, and the diagonal in time is k d²/2 exactly. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Slab
open UV.SlabPhoton.Vacuum UV.RadialPhoton
variable {I:Type} [DecidableEq I] {μ:Measure ℝ} (R:Depth μ) (L:Torus I)


abbrev White (I:Type):=lp (fun _:I=>Signal) 2
def K (z:I × ℝ):White I:=lp.single 2 z.1 ((L.k z.1*depthDifference (R.r z.2) (L.k z.1)) •
  source (L.positive z.1) z.2)
theorem green_same (i:I) (t u:ℝ):
    inner ℝ (K R L (i,t)) (K R L (i,u))=
    L.k i*depthDifference (R.r t) (L.k i)*depthDifference (R.r u) (L.k i)*
    exp (-(L.k i)*|t-u|)/2:=by
  simp only [K,lp.inner_single_left,lp.single_apply_self,real_inner_smul_left,
    real_inner_smul_right,green]
  have p:=L.positive i
  field_simp
theorem green_cross (i j:I) (d:i≠j) (t u:ℝ):
    inner ℝ (K R L (i,t)) (K R L (j,u))=0:=by
  rw [K,K,lp.inner_single_left,lp.single_apply_ne _ _ _ d,inner_zero_right]

theorem exact_cost (i:I) (t:ℝ):‖K R L (i,t)‖^2=2*RadialLight.gain (R.r t) 1 (L.k i)^2:=by
  rw [←real_inner_self_eq_norm_sq,green_same,sub_self,abs_zero,mul_zero,exp_zero,
    gain_sq _ _ (L.positive i)]
  ring

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]

theorem test (x:White I):Measurable fun z=>inner ℝ (K R L z) x:=by
  apply measurable_from_prod_countable_right
  intro i
  simp only [K,lp.inner_single_left,real_inner_smul_left]
  have a:=R.meas
  have c:Continuous (fun t=>inner ℝ (source (L.positive i) t) (x i)):=
    (source_cont _).inner continuous_const
  exact Measurable.mul (by unfold depthDifference;fun_prop) c.measurable

theorem norm_m:Measurable fun z=>‖K R L z‖^2:=by
  apply measurable_from_prod_countable_right
  intro i
  simp_rw [exact_cost]
  exact measurable_const.mul ((R.gain_meas _ _).pow_const _)

end Slab

end UV.RadialLight
