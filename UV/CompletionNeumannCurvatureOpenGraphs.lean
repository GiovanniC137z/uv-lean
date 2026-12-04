import UV.CompletionNeumannCurvatureOpenPushforward
import UV.CompletionNeumannCurvatureSource
import UV.CompletionDiracMaxwellOpenOrderMoments
import Lean.Util.CollectAxioms

/-! Coefficients of the actual open curvature source. Normal refinement
is taken first, the compatible finite Maxwell sample is averaged next,
and only then is the charged Fourier cutoff removed coefficientwise.
External photons use that same sample and retain their Wick contractions
across all closed and open components. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β] [DecidableEq β]

def maxwellCurvatureOpenPhotonCutoffPartition (m : ℝ) {L : ℝ} (hL : 0 < L)
    (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (e : ℝ) : ℂ :=
  let u := maxwellRawModeCutoff (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)
  ∫ ω, maxwellCurvatureNormalOpenCutoff m hL (maxwellGaussianSeedFinite L u ω) s e R Q *
    ∏ b, maxwellTransverseCoefficientMap L (p b) (η b)
      (maxwellGaussianSeedFinite L u ω) ∂maxwellGaussianMeasure

theorem maxwell_curvature_open_photon_graph_identity {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum) (e : ℝ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    let u := maxwellRawModeCutoff (maxwellMarkedPhotonModes (maxwellFullSpinCutoff s) p)
    Integrable (fun ω =>
      maxwellCurvatureNormalOpenCutoff m hL (maxwellGaussianSeedFinite L u ω) s e R Q *
        ∏ b, maxwellTransverseCoefficientMap L (p b) (η b)
          (maxwellGaussianSeedFinite L u ω)) maxwellGaussianMeasure ∧
    maxwellCurvatureOpenPhotonCutoffPartition m hL s R Q p η e =
      maxwellParentOpenPhotonGraphSum m L s (e : ℂ) R Q p η := by
  simpa only [maxwellCurvatureOpenPhotonCutoffPartition,
    maxwell_curvature_normal_open_cutoff_eq hm hL] using
    maxwell_parent_open_photon_compatible_graph_identity hm hL s (e : ℂ) R Q p η

theorem maxwell_curvature_open_photon_partition_eq_polynomial {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    maxwellCurvatureOpenPhotonCutoffPartition m hL s R Q p η =
      fun e : ℝ => (maxwellParentOpenPhotonPolynomial m L s R Q p η).eval (e : ℂ) := by
  funext e
  exact (maxwell_curvature_open_photon_graph_identity hm hL s e R Q p η).2.trans
    (maxwell_parent_open_photon_polynomial_eval m L s (e : ℂ) R Q p η).symm

/-- Real-charge derivatives of the literal finite curvature integral
are the established complete closed/open/photon graph coefficients. -/
theorem maxwell_curvature_open_photon_taylor_coefficient {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (k : ℕ) :
    iteratedDeriv k (maxwellCurvatureOpenPhotonCutoffPartition m hL s R Q p η) 0 /
        (k.factorial : ℂ) =
      (maxwellParentOpenPhotonPolynomial m L s R Q p η).coeff k := by
  rw [maxwell_curvature_open_photon_partition_eq_polynomial hm hL s R Q p η,
    entire_real_restriction_iterated_deriv _
      (maxwellParentOpenPhotonPolynomial m L s R Q p η).differentiable]
  exact complex_polynomial_taylor_coefficient _ k

/-- A fixed external Fourier-spin source is inserted whenever its
finite support is present. The zero values outside that cofinal set do
not change the source cutoff limit. -/
def maxwellCurvatureFixedOpenPhotonCoefficient (m : ℝ) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    if hs : maxwellExternalEndpointSupport left right ⊆ s then
      iteratedDeriv k (maxwellCurvatureOpenPhotonCutoffPartition m hL s
        (maxwellFixedModeReadout s (maxwellExternalLeftIndex s left right hs))
        (maxwellFixedModeInjection s (maxwellExternalRightIndex s left right hs)) p η) 0 /
          (k.factorial : ℂ)
    else 0
  else 0

theorem maxwell_curvature_fixed_open_photon_coefficient_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η L =
      maxwellParentFixedOpenPhotonCoefficient m L s left right k p η := by
  rw [maxwellCurvatureFixedOpenPhotonCoefficient, dif_pos hL,
    maxwellParentFixedOpenPhotonCoefficient]
  split_ifs with hs
  · exact maxwell_curvature_open_photon_taylor_coefficient hm hL s _ _ p η k
  · rfl

theorem maxwell_curvature_open_photon_coefficient_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η L) atTop
      (𝓝 (maxwellExternalOpenCoefficient m L left right k p η)) := by
  simpa only [maxwell_curvature_fixed_open_photon_coefficient_eq hm hL] using
    maxwell_parent_open_photon_coefficient_tendsto hm hL left right k p η

def maxwellCurvatureOpenPhotonCoefficient (m : ℝ)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (L : ℝ) : ℂ :=
  limUnder atTop (fun s => maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η L)

theorem maxwell_curvature_open_photon_coefficient_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    maxwellCurvatureOpenPhotonCoefficient m left right k p η L =
      maxwellExternalOpenCoefficient m L left right k p η :=
  (maxwell_curvature_open_photon_coefficient_tendsto hm hL left right k p η).limUnder_eq

theorem maxwell_curvature_fixed_open_photon_coefficient_depth_integrable
    {m : ℝ} (hm : 0 < m) (s : Finset MaxwellMomentum)
    (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    IntegrableOn (maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η)
      (Ioi 0) ν := by
  apply (maxwell_parent_open_photon_coefficient_order_depth_integrable
    hm s left right k p η ν moment).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_curvature_fixed_open_photon_coefficient_eq hm hL s left right k p η).symm

theorem maxwell_curvature_open_photon_coefficient_depth_integrable
    {m : ℝ} (hm : 0 < m) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    IntegrableOn (maxwellCurvatureOpenPhotonCoefficient m left right k p η) (Ioi 0) ν := by
  apply (maxwell_open_coefficient_order_depth_integrable hm left right k p η ν moment).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_curvature_open_photon_coefficient_eq hm hL left right k p η).symm

/-- The common positive-depth law is applied to each actual source
coefficient. Its order-3k inverse moment controls cutoff removal. This
does not assert an entire finite-charge source after depth averaging. -/
theorem maxwell_curvature_open_photon_coefficient_depth_tendsto
    {m : ℝ} (hm : 0 < m) (left right : r → MaxwellMomentum × Fin 4) (k : ℕ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * k)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum => ∫ L in Ioi (0 : ℝ),
      maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η L ∂ν) atTop
      (𝓝 (∫ L in Ioi (0 : ℝ), maxwellCurvatureOpenPhotonCoefficient m left right k p η L ∂ν)) := by
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ), maxwellCurvatureFixedOpenPhotonCoefficient m s left right k p η L ∂ν) =
        ∫ L in Ioi (0 : ℝ), maxwellParentFixedOpenPhotonCoefficient m L s left right k p η ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_curvature_fixed_open_photon_coefficient_eq hm hL s left right k p η
  have hfull :
      (∫ L in Ioi (0 : ℝ), maxwellCurvatureOpenPhotonCoefficient m left right k p η L ∂ν) =
        ∫ L in Ioi (0 : ℝ), maxwellExternalOpenCoefficient m L left right k p η ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_curvature_open_photon_coefficient_eq hm hL left right k p η
  simp only [hfinite, hfull]
  exact maxwell_parent_open_photon_coefficient_order_depth_tendsto hm left right k p η ν moment

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual curvature open graphs audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_graph_identity,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_partition_eq_polynomial,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_taylor_coefficient,
    `UV.ExpandedFredholm.maxwell_curvature_fixed_open_photon_coefficient_eq,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_coefficient_tendsto,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_coefficient_eq,
    `UV.ExpandedFredholm.maxwell_curvature_fixed_open_photon_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_curvature_open_photon_coefficient_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing actual curvature open graphs root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual curvature open graphs axiom {dependency}"
  Lean.logInfo m!"Actual curvature open graphs roots passed: {roots.size}"
  Lean.logInfo m!"Actual curvature open graphs namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual curvature open graphs transitive axioms: {state.axioms.toList}"
