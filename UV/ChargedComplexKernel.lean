import UV.ChargedEulerSurvival
import UV.ContinueTwoBandFourierSchurTest

/-! Complexification and a row estimate for arbitrary complex data. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.SectorPlane.SlabKernel

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {J : AngularCharge} (b : ChargedBasis J)

def flow (t : ℝ) :=
  complexRadialHeat (angularScale_pos J) b.basis (fun i => (b.energy i)⁻¹) b.eigen t

theorem flow_split (t : ℝ) (f : ComplexRadialL2) :
    flow b t f = complexEmbed ((data b).heat t (realPart f)) +
      Complex.I • complexEmbed ((data b).heat t (imagPart f)) := by
  conv_lhs => rw [←complex_decomposition f]
  unfold flow
  rw [map_add,map_smul,complexRadialHeat_complexEmbed,complexRadialHeat_complexEmbed]
  rfl

theorem flow_kernel {t : ℝ} (ht : 0<t) (f : ComplexRadialL2) :
    ∀ᵐ r ∂radialMeasure, flow b t f r =
      ∫ s, ((data b).heatKernel t r s:ℂ)*f s ∂radialMeasure := by
  let d := data b
  let x := d.heat t (realPart f)
  let y := d.heat t (imagPart f)
  obtain ⟨M,_,hM⟩ := d.heatKernel_uniform ht
  filter_upwards [Lp.coeFn_add (complexEmbed x) (Complex.I • complexEmbed y),
    Lp.coeFn_smul Complex.I (complexEmbed y), complexEmbed_coe x,complexEmbed_coe y,
    d.heatKernel_realization ht (realPart f),d.heatKernel_realization ht (imagPart f)]
    with r ha hb hx hy hu hv
  have hi : Integrable (fun s => (d.heatKernel t r s:ℂ)*f s) radialMeasure := by
    have hm : Measurable (d.heatKernel t r) :=
      (d.heatKernel_continuous ht).measurable.comp (f:=fun s : ℝ => (r,s))
        (measurable_const.prodMk measurable_id)
    exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul'
      (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun s => by rw [Complex.norm_real]; exact hM r s)
  rw [flow_split]
  change (complexEmbed x + Complex.I • complexEmbed y : ComplexRadialL2) r = _
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,hx,hy,smul_eq_mul,mul_comm]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
    rw [show x r = _ from hu]
    refine Eq.trans ?_ (integral_re hi)
    apply integral_congr_ae
    filter_upwards [realPart_coe f] with s hs
    change _ = ((d.heatKernel t r s:ℂ)*f s).re
    simp [hs]
  · simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    rw [show y r = _ from hv]
    refine Eq.trans ?_ (integral_im hi)
    apply integral_congr_ae
    filter_upwards [imagPart_coe f] with s hs
    change _ = ((d.heatKernel t r s:ℂ)*f s).im
    simp [hs]

end UV.ChargedSurvival
