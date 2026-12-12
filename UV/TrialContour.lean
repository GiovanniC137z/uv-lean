import UV.TrialSpectral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Uniform differentiation on a fixed regular circle. Compactness
provides the majorant on an entire parameter neighborhood. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

variable {c t : ℂ} {r : ℝ} {F G : ℂ → ℂ → A}

omit [CompleteSpace A] [NormedAlgebra ℂ A] in
theorem circle_bound
    (hg : ∀ z ∈ sphere c r, ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (t,z)) :
    ∃ B : ℝ, ∀ᶠ u in 𝓝 t, ∀ z ∈ sphere c r, ‖G u z‖ ≤ B := by
  have hc : ContinuousOn (G t) (sphere c r) := by
    intro z hz
    exact ((hg z hz).comp (f := fun w => (t,w))
      (by fun_prop)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hc
  refine ⟨B+1,?_⟩
  apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
  intro z hz
  exact ((hg z hz).norm.eventually (Iio_mem_nhds (show ‖G t z‖ < B+1 by
    have := hB z hz
    linarith))).mono fun _ h => le_of_lt h

omit [CompleteSpace A] in
theorem contour_deriv (hr : 0 ≤ r)
    (hc : ∀ᶠ u in 𝓝 t, ContinuousOn (F u) (sphere c r))
    (hg : ∀ z ∈ sphere c r, ContinuousAt (fun p : ℂ × ℂ => G p.1 p.2) (t,z))
    (hd : ∀ᶠ u in 𝓝 t, ∀ z ∈ sphere c r, HasDerivAt (fun v => F v z) (G u z) u) :
    HasDerivAt (fun u => contour c r (F u)) (contour c r (G t)) t := by
  letI := NormedSpace.restrictScalars ℝ ℂ A
  let K := Icc (0:ℝ) (2 * Real.pi)
  let μ : Measure ℝ := volume.restrict K
  let W (H : ℂ → A) (θ : ℝ) := deriv (circleMap c r) θ • H (circleMap c r θ)
  have hw {H : ℂ → A} (h : ContinuousOn H (sphere c r)) : Continuous (W H) := by
    unfold W
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap _ _).mul continuous_const).smul
      (h.comp_continuous (continuous_circleMap _ _) (circleMap_mem_sphere c hr))
  have hgc : ContinuousOn (G t) (sphere c r) := by
    intro z hz
    exact ((hg z hz).comp (f := fun w => (t,w))
      (by fun_prop)).continuousWithinAt
  obtain ⟨B,hB⟩ := circle_bound hg
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (hB.and hd)
  have hi : Integrable (fun _ : ℝ => |r| * B) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hb : ∀ᵐ θ ∂μ, ∀ u ∈ ball t δ, ‖W (G u) θ‖ ≤ |r| * B := by
    refine Eventually.of_forall fun θ u hu => ?_
    simp only [W,deriv_circleMap,norm_smul,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one]
    exact mul_le_mul_of_nonneg_left ((he hu).1 _ (circleMap_mem_sphere c hr θ)) (abs_nonneg _)
  have hv : ∀ᵐ θ ∂μ, ∀ u ∈ ball t δ, HasDerivAt (fun v => W (F v) θ) (W (G u) θ) u :=
    Eventually.of_forall fun θ u hu =>
      ((he hu).2 _ (circleMap_mem_sphere c hr θ)).const_smul (deriv (circleMap c r) θ)
  have ha := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (bound := fun _ => |r| * B) (F := fun u => W (F u)) (F' := fun u => W (G u)) hδ
    (hc.mono fun _ h => (hw h).aestronglyMeasurable)
    ((hw hc.self_of_nhds).continuousOn.integrableOn_compact isCompact_Icc)
    (hw hgc).aestronglyMeasurable hb hi hv
  simp only [contour,circleIntegral_def_Icc]
  exact ha.2.const_smul ((2 * (Real.pi:ℂ) * Complex.I)⁻¹)

end UV.SectorPlane.Trial
