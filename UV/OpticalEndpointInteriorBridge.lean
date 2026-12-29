import UV.OpticalEndpointInteriorReflection
import UV.NeutralTipGroundKernel

/-! Two positive steps through one interior point give a positive transition. The real integrand is continuous on the open interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace InteriorHeat

open private UV.OpticalPairVolume.heatColumn UV.OpticalPairVolume.heat_column_coe
  UV.OpticalPairVolume.heat_column_pair UV.OpticalPairVolume.heat_on_column from UV.NeutralTipHeatKernel
open private UV.OpticalPairVolume.heat_kernel_integrable_mul UV.OpticalPairVolume.heat_kernel_real_symm
  UV.OpticalPairVolume.heat_kernel_real_compose from UV.NeutralTipGroundKernel

abbrev core := Ioo (0:ℝ) 1
abbrev value (t r s : ℝ) := (neutralFriedrichsKernel t r s).re

theorem ae_core : ∀ᵐ r ∂radialMeasure,r∈core :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

theorem core_symm (t r s : ℝ) : value t r s=value t s r :=
  UV.OpticalPairVolume.heat_kernel_real_symm t r s

theorem core_row (a : ℝ) {r : ℝ} (hr : r∈core) : ContinuousOn (value a r) core :=
  Complex.continuous_re.comp_continuousOn
    ((neutral_friedrichs_kernel_continuousOn a).comp (f:=fun x => (r,x))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hr,hx⟩))

theorem bridge_integrable {a b r s : ℝ} (ha : 0<a) (hr : r∈core) :
    Integrable (fun x => value a r x*value b x s) radialMeasure := by
  have i : Integrable (fun x => neutralFriedrichsKernel a r x*neutralFriedrichsKernel b x s) radialMeasure :=
    (UV.OpticalPairVolume.heat_kernel_integrable_mul a r
      (UV.OpticalPairVolume.heatColumn b s)).congr
      ((UV.OpticalPairVolume.heat_column_coe b s).mono fun x hx =>
        congrArg (neutralFriedrichsKernel a r x * ·) hx)
  apply (Complex.reCLM.integrable_comp i).congr
  filter_upwards [ae_core] with x hx
  change (neutralFriedrichsKernel a r x * neutralFriedrichsKernel b x s).re=_
  rw [Complex.mul_re,(neutral_friedrichs_kernel_nonnegative ha hr hx).2,zero_mul,sub_zero]

theorem join_positive {a b r s z : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈core) (hs : s∈core) (hz : z∈core) (h : 0<value a r z) (g : 0<value b z s) :
    0<value (a+b) r s := by
  refine lt_of_le_of_ne (neutral_friedrichs_kernel_nonnegative (add_pos ha hb) hr hs).1 ?_
  intro he
  have hv : ∫ x,value a r x*value b x s ∂radialMeasure=0 :=
    (UV.OpticalPairVolume.heat_kernel_real_compose ha hb hr hs).trans he.symm
  have en := (integral_eq_zero_iff_of_nonneg_ae (ae_core.mono fun x hx =>
    mul_nonneg (neutral_friedrichs_kernel_nonnegative ha hr hx).1
      (neutral_friedrichs_kernel_nonnegative hb hx hs).1)
      (bridge_integrable (s:=s) (b:=b) ha hr)).mp hv
  have hc : ContinuousOn (fun x => value b x s) core := by
    simp_rw [fun x => core_symm b x s]
    exact core_row b hs
  rw [radial_measure_eq_open] at en
  have e := Measure.eqOn_open_of_ae_eq en isOpen_Ioo ((core_row a hr).mul hc)
    continuousOn_const hz
  exact (mul_pos h g).ne' e

end InteriorHeat

end UV.OpticalMoment
