import UV.CompletionDiracMaxwellAverage
import UV.CompletionDiracMaxwellLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! Actual Fourier-spin compression and its Maxwell expectation limit.

The matrix is the compression of the constructed operator G B. Its entry
formula uses the unsmoothed transverse field and precisely two charged
Poisson factors. A projection-independent exponential bound removes the
carrier cutoff after taking the same Gaussian expectation.
-/

noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology InnerProductSpace ComplexConjugate

namespace UV.ExpandedFredholm

def maxwellDiracCutoffMatrix {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) :
    Matrix s s ℂ :=
  nuclearBasisSection maxwellFourierBasis s
    (freeDiracInverse hm maxwellMomentum * maxwellTransverseInteraction L x)

theorem maxwell_dirac_cutoff_matrix_apply {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) (i j : s) :
    maxwellDiracCutoffMatrix hm L x s i j =
      ((maxwellPoisson L i.val.1 * maxwellPoisson L j.val.1 : ℝ) : ℂ) *
        ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (i.val.1 - j.val.1) μ x *
          (freeDiracPropagator m (maxwellMomentum i.val.1) * euclideanGamma μ)
            i.val.2 j.val.2 := by
  simp only [maxwellDiracCutoffMatrix, nuclearBasisSection, maxwell_fourier_basis_apply]
  exact maxwell_transverse_dirac_vertex_entry hL hm x _ _ _ _

def maxwellDiracCutoffDet {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  (1 + (Complex.I * z) • maxwellDiracCutoffMatrix hm L x s).det

/-- The literal compression determinant is the projected ordinary
nuclear determinant of the same interaction, including the sign i z. -/
theorem maxwell_dirac_cutoff_projected_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    maxwellDiracCutoffDet hm L x s z =
      SectorPlane.schurNuclearDet maxwellNuclearLeft
        (fun i => nuclearBasisProjection maxwellFourierBasis s
          ((-(Complex.I * z)) • freeDiracInverse hm maxwellMomentum
            (maxwellTransverseNuclearVector L i x))) := by
  let A := (-(Complex.I * z)) • freeDiracInverse hm maxwellMomentum
  have hs := maxwell_transverse_nuclear_family_summable hL x
  have hA := nuclear_map_summable A maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x) hs
  change maxwellDiracCutoffDet hm L x s z =
    SectorPlane.schurNuclearDet maxwellNuclearLeft
      (fun i => nuclearBasisProjection maxwellFourierBasis s
        (A (maxwellTransverseNuclearVector L i x)))
  rw [nuclear_projected_det_eq_section maxwellFourierBasis maxwellNuclearLeft
    (fun i => A (maxwellTransverseNuclearVector L i x)) hA s]
  rw [nuclear_operator_map_left A maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x) hs]
  unfold maxwellDiracCutoffDet
  congr 1
  ext i j
  simp only [maxwellDiracCutoffMatrix, nuclearBasisSection, A,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    inner_smul_right, neg_mul, sub_neg_eq_add, maxwellTransverseInteraction]

theorem maxwell_dirac_cutoff_tendsto {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (z : ℂ) :
    Tendsto (fun s => maxwellDiracCutoffDet hm L x s z) atTop
      (𝓝 (maxwellTransverseDiracDet hm hL x z)) := by
  let A := (-(Complex.I * z)) • freeDiracInverse hm maxwellMomentum
  have hA := nuclear_map_summable A maxwellNuclearLeft
    (fun i => maxwellTransverseNuclearVector L i x)
    (maxwell_transverse_nuclear_family_summable hL x)
  exact (nuclear_projected_det_tendsto maxwellFourierBasis maxwellNuclearLeft
    (fun i => A (maxwellTransverseNuclearVector L i x)) hA).congr
      (fun s => (maxwell_dirac_cutoff_projected_eq hm hL x s z).symm)

theorem maxwell_dirac_cutoff_continuous {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    Continuous (fun x => maxwellDiracCutoffDet hm L x s z) := by
  have hc : Continuous (fun x => maxwellDiracCutoffMatrix hm L x s) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp_rw [maxwell_dirac_cutoff_matrix_apply hm hL]
    fun_prop
  exact (continuous_const.add (continuous_const.smul hc)).matrix_det

/-- All carrier compressions have the same integrable Gaussian
exponential majorant as the limiting ordinary determinant. -/
theorem maxwell_dirac_cutoff_bound {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    ‖maxwellDiracCutoffDet hm L x s z‖ ≤
      Real.exp ((∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) *
        ‖z‖ * ‖x‖) := by
  let u := fun i => freeDiracInverse hm maxwellMomentum
    (maxwellTransverseNuclearVector L i x)
  have hs : Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖u i‖) :=
    nuclear_map_summable (freeDiracInverse hm maxwellMomentum) maxwellNuclearLeft
      (fun i => maxwellTransverseNuclearVector L i x)
      (maxwell_transverse_nuclear_family_summable hL x)
  have hp := nuclear_projected_summable maxwellFourierBasis s maxwellNuclearLeft u hs
  have ht : (∑' i, ‖maxwellNuclearLeft i‖ *
      ‖nuclearBasisProjection maxwellFourierBasis s (u i)‖) ≤
      ∑' i, ‖maxwellNuclearLeft i‖ * ‖u i‖ :=
    Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (nuclear_basis_projection_norm_le maxwellFourierBasis s (u i))
      (norm_nonneg (maxwellNuclearLeft i))) hp hs
  have hb : (∑' i, ‖maxwellNuclearLeft i‖ * ‖u i‖) ≤
      (∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) * ‖x‖ :=
    linear_nuclear_tsum_le maxwellNuclearLeft (maxwellTransverseDiracMap hm hL)
      (maxwell_transverse_dirac_map_summable hm hL) x
  have hg := nuclear_det_global_bound maxwellNuclearLeft
    (fun i => nuclearBasisProjection maxwellFourierBasis s (u i)) hp (-(Complex.I * z))
  rw [maxwell_dirac_cutoff_projected_eq hm hL x s z]
  calc
    _ ≤ Real.exp (‖z‖ * ∑' i, ‖maxwellNuclearLeft i‖ *
        ‖nuclearBasisProjection maxwellFourierBasis s (u i)‖) := by
      simpa only [map_smul, u, norm_neg, norm_mul, Complex.norm_I, one_mul] using hg
    _ ≤ Real.exp (‖z‖ *
        ((∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖) * ‖x‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans hb) (norm_nonneg z))
    _ = _ := by congr 1; ring

/-- Finite Fourier determinant expectations converge to the constructed
partition under the very same countable Maxwell coordinate measure. -/
theorem maxwell_dirac_cutoff_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    Tendsto (fun s => ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z
      ∂maxwellGaussianMeasure) atTop (𝓝 (maxwellTransversePartition hm hL z)) := by
  let C := ∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω => Real.exp (C * ‖z‖ * ‖maxwellGaussianSeed L ω‖))
  · exact Eventually.of_forall fun s =>
      (maxwell_dirac_cutoff_continuous hm hL s z).comp_aestronglyMeasurable
        (maxwell_gaussian_seed_aestronglyMeasurable hL)
  · exact Eventually.of_forall fun s => Eventually.of_forall fun ω =>
      maxwell_dirac_cutoff_bound hm hL (maxwellGaussianSeed L ω) s z
  · exact maxwell_gaussian_seed_exponential_norm hL (C * ‖z‖)
  · exact Eventually.of_forall fun ω =>
      maxwell_dirac_cutoff_tendsto hm hL (maxwellGaussianSeed L ω) z

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Maxwell cutoff audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_transverse_interaction_basis_entry,
    `UV.ExpandedFredholm.maxwell_transverse_dirac_vertex_entry,
    `UV.ExpandedFredholm.maxwell_transverse_interaction_symmetric,
    `UV.ExpandedFredholm.maxwell_transverse_interaction_chirality,
    `UV.ExpandedFredholm.maxwell_transverse_partition_entire,
    `UV.ExpandedFredholm.maxwell_transverse_partition_re_pos,
    `UV.ExpandedFredholm.maxwell_gaussian_seed_transverse_coordinates,
    `UV.ExpandedFredholm.maxwell_transverse_coordinate_covariance,
    `UV.ExpandedFredholm.maxwell_transverse_coordinate_finite_probe,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_projected_eq,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_bound,
    `UV.ExpandedFredholm.maxwell_dirac_cutoff_expectation_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Maxwell cutoff root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedFredholm).isPrefixOf name || (`UV.SectorPlane).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedFredholm" ||
        name.toString.startsWith "_private.UV.CompletionDiracMaxwell" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Maxwell cutoff axiom {dependency}"
  Lean.logInfo m!"Maxwell cutoff roots passed: {roots.size}"
  Lean.logInfo m!"Maxwell cutoff namespace audit passed: {names.length}"
  Lean.logInfo m!"Maxwell cutoff transitive axioms: {state.axioms.toList}"
