import UV.ContinueTwoBandGradedWilsonTrace

/-! The root hop contributes a genuine spatial L¹ factor. The native
straight-link averages of every fixed Schwartz derivative have a uniform
L¹ and supremum bound under all momentum translations. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Finset Complex Matrix
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

theorem rooted_wilson_spatial_bounds (f : 𝓢(Spatial,E)) (d : ℕ) (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) :
    (∀ k, ‖gradedWilsonMark f u b q k‖ ≤ SchwartzMap.seminorm ℝ 0 d f) ∧
      Integrable (gradedWilsonMark f u b q) ∧
      (∫ k, ‖gradedWilsonMark f u b q k‖) ≤ ∫ k, ‖iteratedFDeriv ℝ d f k‖ := by
  let F := fun k => iteratedFDeriv ℝ d f k (fun j => (u j).val)
  let V := fun s : Fin d → ℝ => b+∑ j, s j • q j
  let μ := twoBandPathFractions d
  let C := SchwartzMap.seminorm ℝ 0 d f
  let B := ∫ k, ‖iteratedFDeriv ℝ d f k‖
  have hi : Integrable (fun k => ‖iteratedFDeriv ℝ d f k‖) := by
    simpa only [pow_zero,one_mul] using
      (SchwartzMap.integrable_pow_mul_iteratedFDeriv (volume : Measure Spatial) f 0 d)
  have hbound (k : Spatial) : ‖F k‖ ≤ ‖iteratedFDeriv ℝ d f k‖ := by
    simpa only [F,fun j => (u j).property,prod_const_one,mul_one] using
      (iteratedFDeriv ℝ d f k).le_opNorm (fun j => (u j).val)
  have hc : Continuous F := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) E (fun j => (u j).val)).continuous.comp
    (f.smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv'
  have hv : Continuous V := by unfold V; fun_prop
  have hI := hi.mono' hc.aestronglyMeasurable (ae_of_all _ hbound)
  have hx (s : Fin d → ℝ) : Integrable (fun k => F (k+V s)) :=
    (measurePreserving_add_right (volume : Measure Spatial) (V s)).integrable_comp_of_integrable hI
  have hsum (s : Fin d → ℝ) : (∫ k, ‖F (k+V s)‖) = ∫ k, ‖F k‖ :=
    (measurePreserving_add_right (volume : Measure Spatial) (V s)).integral_comp
      (Homeomorph.addRight _).measurableEmbedding (fun k => ‖F k‖)
  let G := fun z : Spatial × (Fin d → ℝ) => F (z.1+V z.2)
  have hGc : Continuous G := hc.comp (continuous_fst.add (hv.comp continuous_snd))
  have hj : Integrable G ((volume : Measure Spatial).prod μ) := by
    apply (integrable_prod_iff' hGc.aestronglyMeasurable).mpr
    exact ⟨ae_of_all _ hx,by simpa only [G,hsum] using (integrable_const (μ := μ) (∫ k, ‖F k‖))⟩
  have hW : Integrable (gradedWilsonMark f u b q) := hj.integral_prod_left
  have hs (k : Spatial) : Integrable (fun s => F (k+V s)) μ :=
    (integrable_const C).mono' (hc.comp (continuous_const.add hv)).aestronglyMeasurable
      (ae_of_all _ fun s => (hbound _).trans (f.norm_iteratedFDeriv_le_seminorm ℝ d _))
  refine ⟨fun k => (norm_integral_le_integral_norm _).trans ((integral_mono (hs k).norm (integrable_const C)
    (fun s => (hbound _).trans (f.norm_iteratedFDeriv_le_seminorm ℝ d _))).trans_eq (by simp [μ,C])),hW,?_⟩
  apply (integral_mono hW.norm hj.norm.integral_prod_left (fun k => norm_integral_le_integral_norm _)).trans
  rw [←integral_prod _ hj.norm,integral_prod_symm _ hj.norm]
  simp only [G,hsum,integral_const,measureReal_univ_eq_one,one_smul]
  exact integral_mono hI.norm hi hbound

/-- Borel dependence on every routed transfer and on the base momentum,
for fixed labelled unit directions. -/
theorem rooted_wilson_measurable [MeasurableSpace E] [BorelSpace E] {A : Type*} [MeasurableSpace A]
    (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial) {b k : A → Spatial}
    {q : Fin d → A → Spatial} (hb : Measurable b) (hk : Measurable k) (hq : ∀ j, Measurable (q j)) :
    Measurable (fun x => gradedWilsonMark f u (b x) (fun j => q j x) (k x)) := by
  let F := fun k => iteratedFDeriv ℝ d f k (fun j => (u j).val)
  have hc : Continuous F := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) E (fun j => (u j).val)).continuous.comp
    (f.smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv'
  have h : Measurable (fun z : A × (Fin d → ℝ) => F (k z.1 + (b z.1 + ∑ j, z.2 j • q j z.1))) :=
    hc.measurable.comp ((hk.comp measurable_fst).add ((hb.comp measurable_fst).add (Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd).smul ((hq j).comp measurable_fst))))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end UV.SectorPlane
