import UV.ParityAnalyticIntervals

/-! The shell average with sharp endpoints is absolutely
integrable on the joint shell and Feynman interval. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {M A R : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hA : 0<A)

def line (b : ℝ → ℝ) (S u : ℝ) := parityFeynman u*b (parityFeynman u*S)/S

include hb hm hA

theorem line_int (R : ℝ) : Integrable (Function.uncurry (line b))
    ((volume.restrict (Ioc A R)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have hc := (integrable_const (M/A) (μ:=volume.restrict (Ioc A R))).mul_prod
    (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  have he : Measurable (Function.uncurry (line b)) := by
    unfold Function.uncurry line parityFeynman;fun_prop
  apply hc.mono' he.aestronglyMeasurable
  have hj : ∀ᵐ p ∂(volume.restrict (Ioc A R)).prod (volume.restrict (Ioo (0:ℝ) 1)),
      p∈Ioc A R ×ˢ Ioo (0:ℝ) 1 := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with _ hs
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu using ⟨hs,hu⟩
  filter_upwards [hj] with p hp
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hp.2
  have hs := hA.trans hp.1.1
  simp only [Function.uncurry,line,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos hs,
    abs_mul,abs_of_pos hh]
  exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hm _))
    hs.le).trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hm 0)) hA hp.1.1.le)

omit hb hm hA in
theorem line_ae (hR : A≤R) :
    (fun u => ∫ S in Ioc A R,line b S u) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun u => parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [←intervalIntegral.integral_of_le hR]
  exact dilation_sharp b (parity_feynman_bounds hu).1 A R

theorem band (hR : A≤R) :
    IntegrableOn (fun u => parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R))
      (Ioo 0 1) ∧
    sharp (parityPhaseCut b) A R=
      ∫ u in Ioo 0 1,parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R) := by
  have hi := line_int hb hm hA R
  have he := line_ae (b:=b) hR
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [←integral_congr_ae he,←integral_integral_swap hi,sharp,intervalIntegral.integral_of_le hR]
  simp only [line,parityPhaseCut,integral_div]

end UV.ParityFinish
