import UV.ExpandedRadialOperatorForcingEnergy
import UV.ExpandedRadialOperatorCutoffEnergy
import UV.ExpandedRadialOperatorFormCore
import UV.ExpandedRadialOperatorFormConvergence

/-! Identification of the actual singular radial closed form with the
closure of its smooth interior Dirichlet tests.  The approximation uses
the actual Green response and explicit smooth cutoffs; no form-core
assumption is introduced. -/

noncomputable section

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ContDiff InnerProductSpace Topology

namespace UV.ExpandedRadialOperator

def cutoffGreenTest {c : ℝ} (hc : 0 < c) (f : radialTests) (n : ℕ) : radialTests :=
  ⟨fun r => radialCutoff ((n : ℝ) + 1) r * greenResponse c (radialTestEmbedding f) r,
    cutoff_smooth (greenResponse_smooth_interior hc f f.property.1)
      (radialCutoff_smooth _) (radialCutoff_tsupport (by positivity)),
    tsupport_mul_subset_left.trans (radialCutoff_tsupport (by positivity))⟩

theorem cutoff_scale_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem cutoffGreenTest_l2_tendsto {c : ℝ} (hc : 0 < c) (f : radialTests) :
    Tendsto (fun n => radialTestEmbedding (cutoffGreenTest hc f n)) atTop
      (𝓝 (greenOperator hc (radialTestEmbedding f))) := by
  have h := (cutoff_l2_tendsto (greenResponse c (radialTestEmbedding f))
    (greenResponse_continuous hc _)).comp cutoff_scale_tendsto
  rw [greenResponse_realization hc (radialTestEmbedding f)] at h
  exact h

theorem cutoffGreenTest_energy_tendsto {c : ℝ} (hc : 0 < c) (f : radialTests) :
    Tendsto (fun n => radialEnergy c (cutoffGreenTest hc f n)) atTop
      (𝓝 (radialEnergy c (greenResponse c (radialTestEmbedding f)))) := by
  have hODE := fun r hr => greenResponse_differential_equation hc f f.property.1.continuous
    (r := r) hr
  obtain ⟨M, hM, hg, hleft, hright⟩ :=
    UV.ExpandedRadialTipBarrier.exists_endpoint_linear_bound
      (greenResponse c (radialTestEmbedding f)) (greenGradient c f) f hc
      (greenResponse_continuous hc _).continuousOn (greenResponse_dirichlet c _).1
      (greenResponse_dirichlet c _).2 f.property.1.continuous.continuousOn
      (fun r hr => (hODE r hr).1) (fun r hr => (hODE r hr).2)
  have h := (cutoff_energy_tendsto c _ _ hM
    (greenResponse_smooth_interior hc f f.property.1)
    (fun r hr => (hODE r hr).1) hg hleft hright
    (continuousForcing_potential_integrable hc f f.property.1.continuous)).comp
      cutoff_scale_tendsto
  simpa only [cutoffGreenTest, Function.comp_def] using h

def complexTestOperator {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    (complexRadialOperator hc).domain :=
  ⟨complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v),
    complex_test_mem hc u v u.property.1 v.property.1 u.property.2 v.property.2⟩

def complexTestForm {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    (radialFormDerivative hc).domain :=
  radialOperator_formVector hc (complexTestOperator hc u v)

theorem complexTestForm_coe {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    (complexTestForm hc u v : ComplexRadialL2) =
      complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v) := rfl

theorem complexTestForm_energy {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    (radialForm hc (complexTestForm hc u v) (complexTestForm hc u v)).re =
      radialEnergy c u + radialEnergy c v := by
  rw [complexTestForm, radialForm_represents_operator]
  exact complexRadialOperator_test_energy hc u v
    u.property.1 v.property.1 u.property.2 v.property.2

def smoothRadialFormGraph {c : ℝ} (hc : 0 < c) :
    Set (ComplexRadialL2 × ComplexRadialL2) :=
  {p | p ∈ (radialFormDerivative hc).graph ∧ p.1 ∈ complexRadialTests}

theorem complexTestForm_graph_mem {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    ((complexTestForm hc u v : ComplexRadialL2),
      radialFormDerivative hc (complexTestForm hc u v)) ∈ smoothRadialFormGraph hc := by
  refine ⟨?_, ⟨u, v, rfl⟩⟩
  rw [LinearPMap.mem_graph_iff]
  exact ⟨complexTestForm hc u v, rfl, rfl⟩

theorem complex_forcing_form_energy {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    let f := complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)
    let U := rangeVector (complexGreen hc) f
    (radialForm hc (radialOperator_formVector hc U) (radialOperator_formVector hc U)).re =
      radialEnergy c (greenResponse c (radialTestEmbedding u)) +
        radialEnergy c (greenResponse c (radialTestEmbedding v)) := by
  dsimp only
  rw [radialForm_represents_operator, complexRadialOperator_green]
  change (⟪complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v),
    complexGreen hc (complexEmbed (radialTestEmbedding u) +
      Complex.I • complexEmbed (radialTestEmbedding v))⟫_ℂ).re = _
  rw [complex_inner_decomposition]
  simp only [realPart_complexGreen, imagPart_complexGreen, map_add,
    realPart_complexEmbed, imagPart_complexEmbed, realPart_I_smul, imagPart_I_smul,
    neg_zero, map_zero, add_zero, zero_add, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  exact congrArg₂ (· + ·)
    (continuousForcing_energy hc u u.property.1.continuous).symm
    (continuousForcing_energy hc v v.property.1.continuous).symm

theorem smooth_forcing_graph_mem_closure {c : ℝ} (hc : 0 < c) (u v : radialTests) :
    operatorFormParam hc
      (complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)) ∈
        closure (smoothRadialFormGraph hc) := by
  let f := complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)
  let U : (complexRadialOperator hc).domain := rangeVector (complexGreen hc) f
  let w : ℕ → (radialFormDerivative hc).domain := fun n =>
    complexTestForm hc (cutoffGreenTest hc u n) (cutoffGreenTest hc v n)
  have hL : Tendsto (fun n => (w n : ComplexRadialL2)) atTop (𝓝 (U : ComplexRadialL2)) := by
    have hu := complexEmbed.continuous.continuousAt.tendsto.comp (cutoffGreenTest_l2_tendsto hc u)
    have hv := complexEmbed.continuous.continuousAt.tendsto.comp (cutoffGreenTest_l2_tendsto hc v)
    simpa only [w, complexTestForm_coe, U, rangeVector, f, map_add, map_smul,
      complexGreen_complexEmbed, Function.comp_def] using hu.add (hv.const_smul Complex.I)
  have hE : Tendsto (fun n => (radialForm hc (w n) (w n)).re) atTop
      (𝓝 (radialForm hc (radialOperator_formVector hc U) (radialOperator_formVector hc U)).re) := by
    have h := (cutoffGreenTest_energy_tendsto hc u).add (cutoffGreenTest_energy_tendsto hc v)
    simpa only [w, complexTestForm_energy, U, f, complex_forcing_form_energy] using h
  have hD := formDerivative_tendsto_of_energy hc w U hL hE
  have hpair := hL.prodMk_nhds hD
  have hAU : complexRadialOperator hc U = f := complexRadialOperator_green hc f
  have hlim : Tendsto (fun n => ((w n : ComplexRadialL2), radialFormDerivative hc (w n)))
      atTop (𝓝 (operatorFormParam hc f)) := by
    rw [radialFormDerivative_operator, hAU] at hpair
    exact hpair
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => complexTestForm_graph_mem hc _ _)

/-- The closed radial form is exactly the closure of the actual smooth
interior test form. Together with `complexTestForm_energy` and the two
representation theorems, this identifies the constructed self-adjoint
operator with the singular Dirichlet Friedrichs realization. -/
theorem radial_friedrichs_form_core {c : ℝ} (hc : 0 < c) :
    closure (smoothRadialFormGraph hc) =
      ((radialFormDerivative hc).graph : Set (ComplexRadialL2 × ComplexRadialL2)) := by
  apply subset_antisymm
  · exact closure_minimal (fun _ h => h.1) (radialFormDerivative_closed hc)
  · rw [← radialFormGraph_eq_closure_smooth_forcing hc]
    apply closure_minimal _ isClosed_closure
    rintro p ⟨f, ⟨u, v, rfl⟩, rfl⟩
    exact smooth_forcing_graph_mem_closure hc u v

end UV.ExpandedRadialOperator
