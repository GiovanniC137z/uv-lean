import UV.OpticalEndpointFormRescale
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! The rescaled scalar functions on the closed radial interval have a common square-root modulus whenever their kinetic forms are bounded. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


abbrev Edge:=↥(Icc (0:ℝ) 1)
def curve (x:C ℂ):BoundedContinuousFunction Edge ℂ:=
  .mkOfCompact ⟨fun y=>scaled x y.val,
    (show Continuous (scaled x) from continuous_iff_continuousAt.mpr fun y=>(scaled_derivative x y).continuousAt).comp continuous_subtype_val⟩

theorem length_le (x:C ℂ) {a b:ℝ} (ha:0≤a) (hb:b≤1) (h:a≤b):
    dist (scaled x b) (scaled x a)≤
      √(b-a)*√(∫ r,‖velocity x r‖^2 ∂dr):=by
  have i:IntegrableOn (fun r=>‖velocity x r‖^2) (Ioo a b):=
    (((velocity_c x).norm.pow 2).integrableOn_Icc (μ:=volume)).mono_set Ioo_subset_Icc_self
  have j:MemLp (fun r=>‖velocity x r‖) 2 (volume.restrict (Ioo a b)):=by
    rw [memLp_two_iff_integrable_sq_norm (velocity_c x).norm.aestronglyMeasurable]
    simpa using i
  have k:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (Ioo a b))
    (f:=fun _=>(1:ℝ)) (g:=fun r=>‖velocity x r‖) Real.HolderConjugate.two_two
    (.of_forall fun _=>zero_le_one) (.of_forall fun _=>norm_nonneg _)
    (memLp_const 1) (by simpa using j)
  simp only [one_mul,rpow_two,←sqrt_eq_rpow,one_pow,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr h)] at k
  rw [dist_eq_norm,←intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _=>scaled_derivative x r) ((velocity_c x).intervalIntegrable ..)]
  refine (intervalIntegral.norm_integral_le_integral_norm h).trans ?_
  rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]
  refine k.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (sqrt_nonneg _))
  exact setIntegral_mono_set (Chart.integral_cont ((velocity_c x).norm.pow 2))
    (.of_forall fun _=>sq_nonneg _) (.of_forall fun _ p=>Ioo_subset_Ioo ha hb p)

theorem modulus (x:C ℂ) {B:ℝ} (h:(∫ r,‖velocity x r‖^2 ∂dr)≤B) (a b:Edge):
    dist (curve x a) (curve x b)≤√(dist a b)*√B:=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg _))
  rw [Subtype.dist_eq,Real.dist_eq]
  rcases le_total b.val a.val with w|w
  · rw [abs_of_nonneg (sub_nonneg.mpr w)]
    exact length_le x b.property.1 a.property.2 w
  rw [dist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w)]
  exact length_le x a.property.1 b.property.2 w

end Lowest

end UV.WilsonForm
