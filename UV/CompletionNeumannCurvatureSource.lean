import UV.CompletionNeumannCurvaturePushforward
import UV.CompletionDiracMaxwellClosedDepth
import Mathlib.Analysis.Complex.RealDeriv
import Lean.Util.CollectAxioms

/-! The actual local-curvature normal limit, followed by its Maxwell
expectation and Fourier limit. The original order of these operations
is retained. Real electric derivatives are identified with the same
source's already derived unrestricted closed graph coefficients. -/

noncomputable section
open Matrix Set Filter MeasureTheory
open scoped Topology BigOperators

namespace UV.ExpandedFredholm

def maxwellCurvatureNormalCutoff (m : ℝ) {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ) : ℂ :=
  limUnder atTop (maxwellNeumannRelativeBerezin m hL x s e)

theorem maxwell_curvature_normal_cutoff_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ) :
    maxwellCurvatureNormalCutoff m hL x s e =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) (e : ℂ) :=
  (maxwell_neumann_curvature_pushforward hm hL x s e).limUnder_eq

def maxwellCurvatureCutoffPartition (m : ℝ) {L : ℝ} (hL : 0 < L)
    (s : Finset MaxwellMomentum) (e : ℝ) : ℂ :=
  ∫ ω, maxwellCurvatureNormalCutoff m hL (maxwellGaussianSeed L ω) s e
    ∂maxwellGaussianMeasure

theorem maxwell_curvature_normal_cutoff_integrable {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum) (e : ℝ) :
    Integrable (fun ω => maxwellCurvatureNormalCutoff m hL
      (maxwellGaussianSeed L ω) s e) maxwellGaussianMeasure := by
  simp only [maxwell_curvature_normal_cutoff_eq hm hL]
  apply (maxwell_gaussian_seed_exponential_norm hL
    ((∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) *
      ‖(e : ℂ)‖)).mono'
  · exact (maxwell_dirac_cutoff_continuous hm hL (maxwellFullSpinCutoff s) (e : ℂ)).comp_aestronglyMeasurable (maxwell_gaussian_seed_aestronglyMeasurable hL)
  · exact Eventually.of_forall fun ω => maxwell_dirac_cutoff_bound hm hL
      (maxwellGaussianSeed L ω) (maxwellFullSpinCutoff s) (e : ℂ)

theorem maxwell_curvature_cutoff_partition_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset MaxwellMomentum) (e : ℝ) :
    maxwellCurvatureCutoffPartition m hL s e =
      maxwellDiracCutoffPartition hm hL (maxwellFullSpinCutoff s) (e : ℂ) := by
  simp only [maxwellCurvatureCutoffPartition, maxwell_curvature_normal_cutoff_eq hm hL,
    maxwellDiracCutoffPartition]

theorem maxwell_curvature_cutoff_partition_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (e : ℝ) :
    Tendsto (fun s => maxwellCurvatureCutoffPartition m hL s e) atTop
      (𝓝 (maxwellTransversePartition hm hL (e : ℂ))) := by
  simpa only [maxwell_curvature_cutoff_partition_eq hm hL,
    maxwellDiracCutoffPartition] using
    maxwell_full_spin_cutoff_expectation_tendsto hm hL (e : ℂ)

def maxwellCurvaturePartition (m : ℝ) {L : ℝ} (hL : 0 < L) (e : ℝ) : ℂ :=
  limUnder atTop (fun s => maxwellCurvatureCutoffPartition m hL s e)

theorem maxwell_curvature_partition_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (e : ℝ) :
    maxwellCurvaturePartition m hL e = maxwellTransversePartition hm hL (e : ℂ) :=
  (maxwell_curvature_cutoff_partition_tendsto hm hL e).limUnder_eq

theorem maxwell_curvature_partition_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    maxwellCurvaturePartition m hL 0 = 1 := by
  rw [maxwell_curvature_partition_eq hm hL, Complex.ofReal_zero,
    maxwell_transverse_partition_zero]

theorem maxwell_curvature_partition_positive {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (e : ℝ) :
    (maxwellCurvaturePartition m hL e).im = 0 ∧
      0 < (maxwellCurvaturePartition m hL e).re := by
  rw [maxwell_curvature_partition_eq hm hL]
  exact ⟨maxwell_transverse_partition_im_zero hm hL e,
    maxwell_transverse_partition_re_pos hm hL e⟩

/-- Restriction to real charge preserves every derivative of the
entire source. Thus the coefficients below are derivatives of the
literal real-charge curvature source, with no added identification. -/
theorem entire_real_restriction_iterated_deriv (F : ℂ → ℂ)
    (hF : Differentiable ℂ F) (n : ℕ) :
    iteratedDeriv n (fun e : ℝ => F (e : ℂ)) =
      fun e : ℝ => iteratedDeriv n F (e : ℂ) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    simp only [iteratedDeriv_succ, ih]
    funext e
    have hd : Differentiable ℂ (iteratedDeriv n F) :=
      (show ContDiff ℂ (n + 1) F from hF.contDiff).differentiable_iteratedDeriv' n
    exact ((hd (e : ℂ)).hasDerivAt.comp_ofReal).deriv

theorem maxwell_curvature_cutoff_taylor_eq_graphs {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum) (n : ℕ) :
    iteratedDeriv n (maxwellCurvatureCutoffPartition m hL s) 0 / (n.factorial : ℂ) =
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n := by
  have he : maxwellCurvatureCutoffPartition m hL s =
      fun e : ℝ => maxwellDiracCutoffPartition hm hL (maxwellFullSpinCutoff s) (e : ℂ) :=
    funext (maxwell_curvature_cutoff_partition_eq hm hL s)
  rw [he, entire_real_restriction_iterated_deriv _
    (maxwell_dirac_cutoff_partition_entire hm hL _)]
  exact maxwell_dirac_cutoff_taylor_eq_coefficient hm hL _ n

theorem maxwell_curvature_partition_taylor_eq_graphs {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    iteratedDeriv n (maxwellCurvaturePartition m hL) 0 / (n.factorial : ℂ) =
      maxwellClosedGraphCoefficient m L n := by
  have he : maxwellCurvaturePartition m hL =
      fun e : ℝ => maxwellTransversePartition hm hL (e : ℂ) :=
    funext (maxwell_curvature_partition_eq hm hL)
  rw [he, entire_real_restriction_iterated_deriv _
    (maxwell_transverse_partition_entire hm hL)]
  exact maxwell_dirac_partition_taylor_eq_closed_graphs hm hL n

def maxwellCurvatureCoefficient (m : ℝ) (n : ℕ) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    iteratedDeriv n (maxwellCurvaturePartition m hL) 0 / (n.factorial : ℂ) else 0

def maxwellCurvatureCutoffCoefficient (m : ℝ) (n : ℕ)
    (s : Finset MaxwellMomentum) (L : ℝ) : ℂ :=
  if hL : 0 < L then
    iteratedDeriv n (maxwellCurvatureCutoffPartition m hL s) 0 / (n.factorial : ℂ) else 0

theorem maxwell_curvature_coefficient_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    maxwellCurvatureCoefficient m n L = maxwellClosedGraphCoefficient m L n := by
  rw [maxwellCurvatureCoefficient, dif_pos hL]
  exact maxwell_curvature_partition_taylor_eq_graphs hm hL n

theorem maxwell_curvature_cutoff_coefficient_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (n : ℕ) (s : Finset MaxwellMomentum) :
    maxwellCurvatureCutoffCoefficient m n s L =
      (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n := by
  rw [maxwellCurvatureCutoffCoefficient, dif_pos hL]
  exact maxwell_curvature_cutoff_taylor_eq_graphs hm hL s n

theorem maxwell_curvature_coefficient_depth_integrable {m : ℝ} (hm : 0 < m)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    IntegrableOn (maxwellCurvatureCoefficient m n) (Ioi 0) ν := by
  apply (maxwell_closed_coefficient_depth_integrable hm n ν moment).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  exact (maxwell_curvature_coefficient_eq hm hL n).symm

theorem maxwell_curvature_coefficient_cutoff_depth_tendsto {m : ℝ} (hm : 0 < m)
    (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * n)) ∂ν) < ⊤) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      ∫ L in Ioi (0 : ℝ), maxwellCurvatureCutoffCoefficient m n s L ∂ν) atTop
      (𝓝 (∫ L in Ioi (0 : ℝ), maxwellCurvatureCoefficient m n L ∂ν)) := by
  have hfinite (s : Finset MaxwellMomentum) :
      (∫ L in Ioi (0 : ℝ), maxwellCurvatureCutoffCoefficient m n s L ∂ν) =
        ∫ L in Ioi (0 : ℝ),
          (maxwellDiracFiniteGraphPolynomial m L (maxwellFullSpinCutoff s)).coeff n ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_curvature_cutoff_coefficient_eq hm hL n s
  have hfull : (∫ L in Ioi (0 : ℝ), maxwellCurvatureCoefficient m n L ∂ν) =
      ∫ L in Ioi (0 : ℝ), maxwellClosedGraphCoefficient m L n ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact maxwell_curvature_coefficient_eq hm hL n
  simp only [hfinite, hfull]
  exact maxwell_closed_coefficient_cutoff_depth_tendsto hm n ν moment

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann curvature source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_curvature_normal_cutoff_eq,
    `UV.ExpandedFredholm.maxwell_curvature_normal_cutoff_integrable,
    `UV.ExpandedFredholm.maxwell_curvature_cutoff_partition_eq,
    `UV.ExpandedFredholm.maxwell_curvature_cutoff_partition_tendsto,
    `UV.ExpandedFredholm.maxwell_curvature_partition_eq,
    `UV.ExpandedFredholm.maxwell_curvature_partition_zero,
    `UV.ExpandedFredholm.maxwell_curvature_partition_positive,
    `UV.ExpandedFredholm.entire_real_restriction_iterated_deriv,
    `UV.ExpandedFredholm.maxwell_curvature_cutoff_taylor_eq_graphs,
    `UV.ExpandedFredholm.maxwell_curvature_partition_taylor_eq_graphs,
    `UV.ExpandedFredholm.maxwell_curvature_coefficient_eq,
    `UV.ExpandedFredholm.maxwell_curvature_cutoff_coefficient_eq,
    `UV.ExpandedFredholm.maxwell_curvature_coefficient_depth_integrable,
    `UV.ExpandedFredholm.maxwell_curvature_coefficient_cutoff_depth_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann curvature source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann curvature source axiom {dependency}"
  Lean.logInfo m!"Neumann curvature source roots passed: {roots.size}"
  Lean.logInfo m!"Neumann curvature source namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann curvature source transitive axioms: {state.axioms.toList}"
