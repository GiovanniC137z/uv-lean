import UV.ParityAnalyticContrast

/-! Fubini at the common lower endpoint. The anchoring removes
only the real, transfer-independent part of the form factor.
It is used to identify the discontinuity of the same source. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {x a M : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hx : 0<x) (ha : 0<a)
include hb hm hx ha

theorem contrast_int :
    Integrable (contrast b x a) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  have hh := heat_measurable hb
  have hc : Measurable (contrast b x a) := by
    unfold contrast heatIntegrand parityFeynman;fun_prop
  have hi := ((cauchy_int.mul_const (uniformCost M x a)).integrableOn (s:=Ioi (0:ℝ))).mul_prod
    (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  apply hi.mono' hc.aestronglyMeasurable
  have hj : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1)),
      p∈Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1 := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with _ ht
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu using ⟨ht,hu⟩
  filter_upwards [hj] with p hp
  simp only [mul_one]
  exact contrast_cost hb hm hx ha hp.1 hp.2

theorem contrast_panel {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    ((∫ t in Ioi 0,contrast b x a (t,u) : ℝ):ℂ)=panel b a x u := by
  have hh := (parity_feynman_bounds hu).1
  have he (t : ℝ) : contrast b x a (t,u)=
      parityFeynman u*heatPair b (parityFeynman u*x) (parityFeynman u*a) t := by
    simp only [contrast,heatIntegrand,heatPair]
    ring
  simp_rw [he,integral_const_mul,ofReal_mul,panel_scale b a x hu]
  rw [(heat_pair hb hm (mul_pos hh hx) (mul_pos hh ha)).2,ofReal_mul,ofReal_mul]

def changeHeat (b : ℝ → ℝ) (x a t : ℝ) :=
  parityHeatPolarization b x t-parityHeatPolarization b a t

theorem heat_contrast :
    IntegrableOn (changeHeat b x a) (Ioi 0) ∧
    ((∫ t in Ioi 0,changeHeat b x a t : ℝ):ℂ)=continuation b a x := by
  have hi := contrast_int hb hm hx ha
  have h {z t : ℝ} (hz : 0<z) (ht : 0<t) :
      IntegrableOn (heatIntegrand b z t) (Ioo 0 1) := by
    apply (integrable_const (M/z*t^(-2:ℝ)) (μ:=volume.restrict (Ioo (0:ℝ) 1))).mono'
    · exact (show Continuous (heatIntegrand b z t) by
        unfold heatIntegrand parityFeynman; fun_prop).aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hu => heat_tail hb hm hz ht hu
  have he : changeHeat b x a =ᵐ[volume.restrict (Ioi 0)]
      fun t => ∫ u in Ioo 0 1,contrast b x a (t,u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [changeHeat,heat_form ht,heat_form ht,←integral_sub (h hx ht) (h ha ht)]
    rfl
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_real hx
  refine ⟨hi.integral_prod_left.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_integral_swap (f:=fun t u => contrast b x a (t,u)) hi,
    ←integral_complex_ofReal,continuation,panel_identity hb hm hc hd]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hu => contrast_panel hb hm hx ha hu)

end UV.ParityFinish
