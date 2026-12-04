import UV.CompletionDiracMaxwellOpenOrderMoments
import UV.CompletionDiracMaxwellClosedDepth
import UV.CompletionDiracMaxwellWeightedBounds

/-! The fixed-order source statements for manuscript theorem `thm:g5M-Dirac`.
The bordered coefficients use the freely normalized normal pushforward. The
charged and photon probes, including repeated Fourier modes, refer to the same
Gaussian field. A single depth parameter is integrated after the full graph
has been formed. The positive-depth partition uses real or complex coupling. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace UV.ExpandedFredholm

/-- The fixed-depth vacuum coefficient, real positivity, fixed-mode source
coefficient limit and absolute sum for each individual graph at that order. -/
theorem dirac_parent_fixed_order_uv {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (k : ℕ)
    (left right : r → MaxwellMomentum × Fin 4)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) :
    Differentiable ℂ (maxwellTransversePartition hm hL) ∧
    (∀ e : ℝ, (maxwellTransversePartition hm hL (e : ℂ)).im = 0 ∧
      0 < (maxwellTransversePartition hm hL (e : ℂ)).re) ∧
    iteratedDeriv k (maxwellTransversePartition hm hL) 0 / (k.factorial : ℂ) =
      maxwellClosedGraphCoefficient m L k ∧
    Tendsto (fun s : Finset MaxwellMomentum =>
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em)
      atTop (𝓝 (maxwellExternalOpenCoefficient m L left right k ep em)) ∧
    ∀ d : MaxwellOpenGraphIndex r β k, Summable (fun q =>
      ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖) :=
  ⟨maxwell_transverse_partition_entire hm hL, fun e =>
    ⟨maxwell_transverse_partition_im_zero hm hL e, maxwell_transverse_partition_re_pos hm hL e⟩,
    maxwell_dirac_partition_taylor_eq_closed_graphs hm hL k,
    maxwell_parent_open_photon_coefficient_tendsto hm hL left right k ep em,
    fun d => maxwell_open_indexed_graph_summable hm hL left right d ep em⟩

/-- For a finite free depth law, only its near-zero inverse moment of order
`3*k` is required at order `k`. The single integral includes all charged lines,
their contractions, and the fixed probes. -/
theorem dirac_parent_common_depth_uv {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]
    {m : ℝ} (hm : 0 < m) (k : ℕ) (left right : r → MaxwellMomentum × Fin 4)
    (ep : β → MaxwellMomentum) (em : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    (∀ d : MaxwellOpenGraphIndex r β k, (∫⁻ L in Ioi (0 : ℝ), ∑' q,
      ENNReal.ofReal ‖maxwellExternalOpenIndexedAmplitude m L left right d ep em q‖ ∂ν) < ⊤) ∧
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellParentFixedOpenPhotonCoefficient m L s left right k ep em ∂ν) atTop
      (𝓝 (∫ L in Ioi (0 : ℝ), maxwellExternalOpenCoefficient m L left right k ep em ∂ν)) :=
  ⟨fun d => maxwell_open_indexed_graph_order_shared_depth hm left right d ep em ν moment,
    maxwell_parent_open_photon_coefficient_order_depth_tendsto hm left right k ep em ν moment⟩

end UV.ExpandedFredholm

#print axioms UV.ExpandedFredholm.dirac_parent_fixed_order_uv
#print axioms UV.ExpandedFredholm.dirac_parent_common_depth_uv
