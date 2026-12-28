import UV.ParityAnalyticDilation

/-! Absolute Fubini for the subtracted transverse density and
holomorphy of its continuation with the same reference. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {M D E : ℝ} {a z : ℂ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M)
include hb hm

theorem panel_joint (ha : Guard a D) (hz : Guard z E) :
    Integrable (fun p : ℝ×ℝ => resolvent (layer b p.1) z a p.2)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0))) := by
  have hd := (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1))).mul_prod
    ((cauchy_int.mul_const (M*(E*D)*‖a-z‖)).integrableOn (s:=Ioi (0:ℝ)))
  apply hd.mono'
  · apply Measurable.aestronglyMeasurable
    unfold resolvent layer parityFeynman
    fun_prop
  have h : ∀ᵐ p ∂(volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ))),
      p∈Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioi)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with _ hv using ⟨hu,hv⟩
  filter_upwards [h] with p hp
  simp only [one_mul]
  exact panel_bound hm ha hz hp.1 hp.2

theorem panel_int (ha : Guard a D) (hz : Guard z E) :
    IntegrableOn (panel b a z) (Ioo 0 1) := (panel_joint hb hm ha hz).integral_prod_left

theorem panel_identity (ha : Guard a D) (hz : Guard z E) :
    transform (parityPhaseCut b) a z=∫ u in Ioo 0 1,panel b a z u := by
  simp only [panel,transform]
  rw [integral_integral_swap (panel_joint hb hm ha hz)]
  apply integral_congr_ae
  exact .of_forall fun v => by
    simp only [resolvent,parityPhaseCut,layer,integral_mul_const,integral_complex_ofReal]

def continuation (b : ℝ → ℝ) (a z : ℂ) := transform (parityPhaseCut b) a z

theorem continuation_diff (ha : Guard a D) (hz : Guard z E) :
    DifferentiableAt ℂ (continuation b a) z :=
  (transform_deriv (parity_phase_cut_measurable hb) (parity_phase_cut_bound hm)
    ha hz).differentiableAt

end UV.ParityFinish
