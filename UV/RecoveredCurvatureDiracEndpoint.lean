import UV.CompletionNeumannCurvatureOpenGraphs

/-! Fixed-order graphs of the represented curvature in
`cor:g5R-induced-Dirac`. The coefficient below is a derivative of
the normalized local curvature source with the actual probe insertions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

theorem induced_curvature_fixed_order_uv {r β : Type*} [Fintype r] [DecidableEq r]
    [Fintype β] [DecidableEq β] {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (k : ℕ)
    (left right : r → MaxwellMomentum × Fin 4) (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    (∀ e : ℝ, (maxwellCurvaturePartition m hL e).im = 0 ∧
      0 < (maxwellCurvaturePartition m hL e).re) ∧
    iteratedDeriv k (maxwellCurvaturePartition m hL) 0 / (k.factorial : ℂ) =
      maxwellClosedGraphCoefficient m L k ∧
    Tendsto (fun s : Finset MaxwellMomentum =>
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k ep em L) atTop
      (𝓝 (maxwellExternalOpenCoefficient m L left right k ep em)) ∧
    ∀ d : MaxwellOpenGraphIndex r β k, Summable (fun q =>
      ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖) :=
  ⟨maxwell_curvature_partition_positive hm hL,
    maxwell_curvature_partition_taylor_eq_graphs hm hL k,
    maxwell_curvature_open_photon_coefficient_tendsto hm hL left right k ep em,
    fun d => maxwell_open_indexed_graph_summable hm hL left right d ep em⟩

theorem induced_curvature_common_depth_uv {r β : Type*} [Fintype r] [DecidableEq r]
    [Fintype β] [DecidableEq β] {m : ℝ} (hm : 0 < m) (k : ℕ)
    (left right : r → MaxwellMomentum × Fin 4) (ep : β → MaxwellMomentum) (em : β → Fin 4)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    (∀ d : MaxwellOpenGraphIndex r β k, (∫⁻ L in Ioi (0 : ℝ), ∑' q,
      ENNReal.ofReal ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖ ∂ν) < ⊤) ∧
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k ep em L ∂ν) atTop
      (𝓝 (∫ L in Ioi (0 : ℝ), maxwellCurvatureOpenPhotonCoefficient m left right k ep em L ∂ν)) :=
  ⟨fun d => maxwell_open_indexed_graph_order_shared_depth hm left right d ep em ν moment,
    maxwell_curvature_open_photon_coefficient_depth_tendsto hm left right k ep em ν moment⟩

end UV.ExpandedFredholm

#print axioms UV.ExpandedFredholm.induced_curvature_fixed_order_uv
#print axioms UV.ExpandedFredholm.induced_curvature_common_depth_uv
