import UV.ContinuationPoleBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A symmetric principal value only needs differentiability at the selected regular mass. The square-root threshold can occur elsewhere on the integration axis. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

theorem local_test_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hd : DifferentiableAt ℝ f 0) (hi : Integrable f) :
    IntegrableOn (symmetricTest f) (Ioi (0:ℝ)) := by
  have hmeas : Measurable (symmetricTest f) :=
    (hf.measurable.sub (hf.measurable.comp measurable_neg)).div measurable_id
  have hneg : DifferentiableAt ℝ (fun x => f (-x)) 0 := by
    exact (show DifferentiableAt ℝ f (-(0:ℝ)) by simpa using hd).comp 0
      ((differentiableAt_fun_id (𝕜:=ℝ) (x:=(0:ℝ))).neg)
  let d := deriv (fun x => f x - f (-x)) 0
  have ht : Tendsto (symmetricTest f) (𝓝[>] 0) (𝓝 d) := by
    simpa only [Pi.sub_apply,zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul,←div_eq_inv_mul]
      using (hd.sub hneg).hasDerivAt.tendsto_slope_zero_right
  obtain ⟨δ,hδ,hbound⟩ := Metric.mem_nhdsWithin_iff.mp
    (ht.norm.eventually (gt_mem_nhds (show ‖d‖ < ‖d‖+1 by linarith)))
  have hpos := half_pos hδ
  have ha : IntegrableOn (symmetricTest f) (Ioc 0 (δ/2)) := by
    apply (integrableOn_const (C:=‖d‖+1) (by simp)).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with D hD
    have hball : D ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hD.1]
      exact hD.2.trans_lt (half_lt_self hδ)
    exact le_of_lt (hbound ⟨hball,hD.1⟩)
  have hb : IntegrableOn (symmetricTest f) (Ioi (δ/2)) := by
    refine (((hi.sub hi.comp_neg).norm.div_const (δ/2)).integrableOn
      (s:=Ioi (δ/2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with D hD
    have hh : δ/2<D := hD
    rw [symmetricTest,norm_div,Real.norm_of_nonneg (hpos.trans hh).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hh.le
  rw [←Ioc_union_Ioi_eq_Ioi hpos.le]
  exact ha.union hb

theorem local_symmetric_limit {f : ℝ → ℝ} 
    (hf : Continuous f) (hd : DifferentiableAt ℝ f 0) (hi : Integrable f) :
    Tendsto (fun ε : ℝ => ∫ D in Ioi (0 : ℝ), polePV ε D * (f D - f (-D)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ D in Ioi (0 : ℝ), symmetricTest f D)) := by
  have hY : Measurable (symmetricTest f) := by
    unfold symmetricTest
    exact (hf.measurable.sub (hf.measurable.comp measurable_neg)).div
      measurable_id
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0 : ℝ)) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ε D : ℝ => (D ^ 2 / (D ^ 2 + ε ^ 2)) * symmetricTest f D)
    (f := symmetricTest f) (fun D => ‖symmetricTest f D‖) ?_ ?_
    (local_test_integrable hf hd hi).norm ?_
  · refine h.congr' (Eventually.of_forall fun ε => integral_congr_ae ?_)
    change ∀ᵐ D ∂volume.restrict (Ioi (0 : ℝ)),
      (D ^ 2 / (D ^ 2 + ε ^ 2)) * symmetricTest f D = polePV ε D * (f D - f (-D))
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun D hD => ?_
    have hDp : 0 < D := hD
    have hden : D ^ 2 + ε ^ 2 ≠ 0 := by positivity
    unfold polePV symmetricTest
    field_simp
  · exact Eventually.of_forall fun ε =>
      (((measurable_id.pow_const 2).div ((measurable_id.pow_const 2).add measurable_const)).mul
        hY).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun D hD => ?_
    have hDp : 0 < D := hD
    have hden : 0 < D ^ 2 + ε ^ 2 := by positivity
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hden).2 (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun D hD => ?_
    have hDp : 0 < D := hD
    have h := ((continuous_const (y := D ^ 2)).div (by fun_prop :
      Continuous (fun ε : ℝ => D ^ 2 + ε ^ 2)) (fun ε => by positivity :
      ∀ ε : ℝ, D ^ 2 + ε ^ 2 ≠ 0)).continuousAt (x := (0 : ℝ))
    change ContinuousAt (fun ε : ℝ => D ^ 2 / (D ^ 2 + ε ^ 2)) 0 at h
    have ht : Tendsto (fun ε : ℝ => D ^ 2 / (D ^ 2 + ε ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [hDp.ne'] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using ht.mul_const (symmetricTest f D)

theorem local_pv_limit {f : ℝ → ℝ} (hf : Continuous f)
    (hd : DifferentiableAt ℝ f 0) (hi : Integrable f) :
    Tendsto (fun ε : ℝ => ∫ D : ℝ,polePV ε D * f D)
      (𝓝[>] 0) (𝓝 (∫ D in Ioi (0:ℝ),symmetricTest f D)) := by
  refine (local_symmetric_limit hf hd hi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pole_pv_test_symmetrize hi hε).symm

end UV.MassShell