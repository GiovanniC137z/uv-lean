import UV.CompletionDiracMaxwellCutoff
import Mathlib.Order.Filter.AtTopBot.Prod
import Lean.Util.CollectAxioms

/-! Joint removal of carrier and actual Gaussian-coordinate cutoffs.

The two finite cutoffs tend independently to their full sets. A single
weighted absolute Gaussian sum dominates every finite seed. The proof
therefore does not exchange two iterated limits or assume uniform
continuity of determinants on an unbounded field space.
-/

noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology InnerProductSpace ComplexConjugate

namespace UV.ExpandedFredholm

section VaryingProjection

variable {α I J E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem nuclear_basis_projection_varying_tendsto (b : HilbertBasis J ℂ H)
    {l : Filter α} (s : α → Finset J) (hs : Tendsto s l atTop)
    (y : α → H) (y₀ : H) (hy : Tendsto y l (nhds y₀)) :
    Tendsto (fun a => nuclearBasisProjection b (s a) (y a)) l (nhds y₀) := by
  have hp := (nuclear_basis_projection_tendsto b y₀).comp hs
  have hn : Tendsto (fun a => ‖y a - y₀‖ +
      ‖nuclearBasisProjection b (s a) y₀ - y₀‖) l (nhds 0) := by
    simpa only [sub_self, norm_zero, zero_add] using
      (hy.sub_const y₀).norm.add (hp.sub_const y₀).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hn
  intro a
  calc
    _ = ‖nuclearBasisProjection b (s a) (y a - y₀) +
        (nuclearBasisProjection b (s a) y₀ - y₀)‖ := by
      rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖nuclearBasisProjection b (s a) (y a - y₀)‖ +
        ‖nuclearBasisProjection b (s a) y₀ - y₀‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (nuclear_basis_projection_norm_le b (s a) _) _

/-- A convergent, uniformly bounded field net and an independently
exhausting carrier projection converge in the same determinant series.
The summable product majorant is derived from the linear nuclear maps. -/
theorem linear_nuclear_joint_projection_tendsto [DecidableEq I]
    (b : HilbertBasis J ℂ H) (v : I → H) (A : I → E →L[ℝ] H)
    (hA : Summable (fun i => ‖v i‖ * ‖A i‖)) (c : ℂ)
    {l : Filter α} (s : α → Finset J) (hs : Tendsto s l atTop)
    (x : α → E) (x₀ : E) (hx : Tendsto x l (nhds x₀))
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ a, ‖x a‖ ≤ R) :
    Tendsto (fun a => SectorPlane.schurNuclearDet v
      (fun i => nuclearBasisProjection b (s a) (c • A i (x a)))) l
      (nhds (SectorPlane.schurNuclearDet v (fun i => c • A i x₀))) := by
  let w := fun i => (‖c‖ * (‖v i‖ * ‖A i‖)) * R
  have hw : Summable w := (hA.mul_left ‖c‖).mul_right R
  have hw0 (i : I) : 0 ≤ w i := by dsimp [w]; positivity
  have hpoint (i : I) : Tendsto
      (fun a => nuclearBasisProjection b (s a) (c • A i (x a))) l
      (nhds (c • A i x₀)) :=
    nuclear_basis_projection_varying_tendsto b s hs _ _
      (((A i).continuous.tendsto x₀).comp hx |>.const_smul c)
  have hweight (a : α) (i : I) :
      ‖v i‖ * ‖nuclearBasisProjection b (s a) (c • A i (x a))‖ ≤ w i := by
    calc
      _ ≤ ‖v i‖ * ‖c • A i (x a)‖ :=
        mul_le_mul_of_nonneg_left (nuclear_basis_projection_norm_le b (s a) _)
          (norm_nonneg _)
      _ = ‖c‖ * (‖v i‖ * ‖A i (x a)‖) := by rw [norm_smul]; ring
      _ ≤ ‖c‖ * ((‖v i‖ * ‖A i‖) * ‖x a‖) :=
        mul_le_mul_of_nonneg_left (linear_nuclear_weight_le v A i (x a)) (norm_nonneg c)
      _ = (‖c‖ * (‖v i‖ * ‖A i‖)) * ‖x a‖ := (mul_assoc _ _ _).symm
      _ ≤ w i := mul_le_mul_of_nonneg_left (hb a) (by positivity)
  apply tendsto_tsum_of_dominated_convergence (products_summable w hw0 hw)
  · intro t
    have hm : Tendsto (fun a => Matrix.of (fun i j : t =>
        -inner ℂ (v i) (nuclearBasisProjection b (s a) (c • A j (x a))))) l
        (nhds (Matrix.of (fun i j : t => -inner ℂ (v i) (c • A j x₀)))) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (tendsto_const_nhds.inner (𝕜 := ℂ) (hpoint j)).neg
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hm
  · exact Eventually.of_forall fun a t =>
      (nuclear_minor_norm_le v
        (fun i => nuclearBasisProjection b (s a) (c • A i (x a))) t).trans
        (Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun i _ => hweight a i))

end VaryingProjection

def maxwellGaussianSeedFinite (L : ℝ) (u : Finset MaxwellGaussianIndex)
    (ω : MaxwellGaussianSample) : MaxwellCoefficientSpace :=
  ∑ j ∈ u, maxwellGaussianSeedTerm L j ω

/-- Retaining a photon mode retains all four polarization seeds and
both real quadratures. Symmetry under p↦-p will give the ordinary
compatible real-field Fourier truncation. -/
def maxwellRawModeCutoff (u : Finset MaxwellMomentum) : Finset MaxwellGaussianIndex :=
  (u.product Finset.univ).product Finset.univ

def maxwellCompatiblePhotonModes (s : Finset (MaxwellMomentum × Fin 4)) :
    Finset MaxwellMomentum :=
  (s.product s).image (fun ij => ij.1.1 - ij.2.1)

theorem maxwell_compatible_photon_modes_cover
    (s : Finset (MaxwellMomentum × Fin 4)) (i j : s) :
    i.val.1 - j.val.1 ∈ maxwellCompatiblePhotonModes s := by
  exact Finset.mem_image.mpr ⟨(i.val, j.val),
    Finset.mem_product.mpr ⟨i.property, j.property⟩, rfl⟩

theorem maxwell_compatible_photon_modes_symmetric
    (s : Finset (MaxwellMomentum × Fin 4)) (p : MaxwellMomentum) :
    p ∈ maxwellCompatiblePhotonModes s ↔ -p ∈ maxwellCompatiblePhotonModes s := by
  have hn (q : MaxwellMomentum) (hq : q ∈ maxwellCompatiblePhotonModes s) :
      -q ∈ maxwellCompatiblePhotonModes s := by
    obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨(j, i),
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hij).2,
        (Finset.mem_product.mp hij).1⟩, ?_⟩
    change j.1 - i.1 = -q
    rw [← he]
    exact (neg_sub i.1 j.1).symm
  exact ⟨hn p, fun h => by simpa only [neg_neg] using hn (-p) h⟩

theorem maxwell_gaussian_seed_finite_raw_coordinate (L : ℝ)
    (u : Finset MaxwellMomentum) (p : MaxwellMomentum) (μ : Fin 4)
    (ω : MaxwellGaussianSample) :
    maxwellCoefficientMap L p μ
      (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω) =
      if p ∈ u then maxwellRawGaussianCoefficient p μ ω else 0 := by
  classical
  rw [maxwellGaussianSeedFinite, map_sum]
  simp [maxwellRawModeCutoff, Finset.sum_product, maxwell_coefficient_seed_term,
    Fin.sum_univ_two, maxwellRawGaussianCoefficient]

/-- A sign-symmetric retained mode set produces exactly the ordinary
unsmoothed transverse field multiplied by its Fourier cutoff indicator. -/
theorem maxwell_gaussian_seed_finite_transverse_coordinate (L : ℝ)
    (u : Finset MaxwellMomentum) (hu : ∀ p, p ∈ u ↔ -p ∈ u)
    (p : MaxwellMomentum) (μ : Fin 4) (ω : MaxwellGaussianSample) :
    maxwellTransverseCoefficientMap L p μ
      (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω) =
      if p ∈ u then maxwellGaussianCoefficient p μ ω else 0 := by
  classical
  have hreal (ν : Fin 4) : maxwellRealityCoefficientMap L p ν
      (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω) =
      if p ∈ u then maxwellRealityGaussianCoefficient p ν ω else 0 := by
    rw [maxwell_reality_coefficient_apply]
    change (maxwellCoefficientMap L p ν _ + conj (maxwellCoefficientMap L (-p) ν _)) / 2 = _
    rw [maxwell_gaussian_seed_finite_raw_coordinate, maxwell_gaussian_seed_finite_raw_coordinate]
    by_cases hp : p ∈ u
    · rw [if_pos hp, if_pos ((hu p).mp hp), if_pos hp,
        maxwell_reality_gaussian_eq_pair]
    · simp only [if_neg hp, if_neg (fun h => hp ((hu p).mpr h)), map_zero,
        zero_add, zero_div]
  simp only [maxwellTransverseCoefficientMap, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, hreal, Complex.real_smul]
  by_cases hp : p ∈ u
  · simp only [if_pos hp, maxwellGaussianCoefficient]
  · simp only [if_neg hp, mul_zero, Finset.sum_const_zero]

theorem maxwell_raw_mode_cutoff_cofinal : Tendsto maxwellRawModeCutoff atTop atTop := by
  classical
  apply Monotone.tendsto_atTop_finset
  · intro u v huv
    exact Finset.product_subset_product_left (Finset.product_subset_product_left huv)
  · rintro ⟨⟨p, μ⟩, b⟩
    exact ⟨{p}, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self p, Finset.mem_univ μ⟩, Finset.mem_univ b⟩⟩

/-- A compatible ordinary photon cutoff containing all retained
carrier differences leaves the actual finite charged matrix unchanged.
This identifies the finite-dimensional Maxwell source used by Wick
expansion with the same continuum Gaussian-coordinate construction. -/
theorem maxwell_compatible_photon_cutoff_matrix_ae_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset (MaxwellMomentum × Fin 4))
    (u : Finset MaxwellMomentum) (hu : ∀ p, p ∈ u ↔ -p ∈ u)
    (hcover : ∀ i j : s, i.val.1 - j.val.1 ∈ u) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      maxwellDiracCutoffMatrix hm L
        (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω) s =
      maxwellDiracCutoffMatrix hm L (maxwellGaussianSeed L ω) s := by
  filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
  ext i j
  rw [maxwell_dirac_cutoff_matrix_apply hm hL, maxwell_dirac_cutoff_matrix_apply hm hL]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  rw [maxwell_gaussian_seed_finite_transverse_coordinate L u hu,
    if_pos (hcover i j), hω]

theorem maxwell_compatible_photon_cutoff_det_ae_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset (MaxwellMomentum × Fin 4))
    (u : Finset MaxwellMomentum) (hu : ∀ p, p ∈ u ↔ -p ∈ u)
    (hcover : ∀ i j : s, i.val.1 - j.val.1 ∈ u) :
    ∀ᵐ ω ∂maxwellGaussianMeasure, ∀ z : ℂ,
      maxwellDiracCutoffDet hm L
        (maxwellGaussianSeedFinite L (maxwellRawModeCutoff u) ω) s z =
      maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z := by
  filter_upwards [maxwell_compatible_photon_cutoff_matrix_ae_eq hm hL s u hu hcover]
    with ω hω
  intro z
  exact congrArg (fun M => (1 + (Complex.I * z) • M).det) hω

theorem maxwell_gaussian_seed_finite_continuous (L : ℝ) (u : Finset MaxwellGaussianIndex) :
    Continuous (maxwellGaussianSeedFinite L u) :=
  continuous_finset_sum u (fun j _ => maxwell_gaussian_seed_term_continuous L j)

theorem maxwell_gaussian_seed_finite_norm_bound (L : ℝ)
    (ω : MaxwellGaussianSample)
    (hω : Summable (fun j => ‖maxwellGaussianSeedTerm L j ω‖))
    (u : Finset MaxwellGaussianIndex) :
    ‖maxwellGaussianSeedFinite L u ω‖ ≤
      ∑' j, maxwellGaussianWeight L j * |ω j| := by
  have h := (norm_sum_le u (fun j => maxwellGaussianSeedTerm L j ω)).trans
    (hω.sum_le_tsum u (fun _ _ => norm_nonneg _))
  simpa only [maxwellGaussianSeedFinite, maxwell_gaussian_seed_term_norm] using h

/-- Both finite cutoffs may increase independently. Finite raw
coordinates are passed through the same exact transverse/reality map,
and their full Gaussian field is recovered almost surely. -/
theorem maxwell_dirac_joint_cutoff_ae_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      Tendsto (fun su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex =>
        maxwellDiracCutoffDet hm L (maxwellGaussianSeedFinite L su.2 ω) su.1 z)
        atTop (nhds (maxwellTransverseDiracDet hm hL (maxwellGaussianSeed L ω) z)) := by
  filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
  have hf : Tendsto (Prod.fst :
      Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex → _) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hg : Tendsto (Prod.snd :
      Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex → _) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hx : Tendsto (fun su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex =>
      maxwellGaussianSeedFinite L su.2 ω) atTop (nhds (maxwellGaussianSeed L ω)) :=
    hω.of_norm.hasSum.comp hg
  let R := ∑' j, maxwellGaussianWeight L j * |ω j|
  have hR : 0 ≤ R := tsum_nonneg fun j =>
    mul_nonneg (maxwell_poisson_pos _ _).le (abs_nonneg _)
  have ht := linear_nuclear_joint_projection_tendsto maxwellFourierBasis
    maxwellNuclearLeft (maxwellTransverseDiracMap hm hL)
    (maxwell_transverse_dirac_map_summable hm hL) (-(Complex.I * z))
    Prod.fst hf _ _ hx R hR (fun su => maxwell_gaussian_seed_finite_norm_bound L ω hω su.2)
  rw [maxwell_transverse_dirac_det_eq]
  exact ht.congr (fun su =>
    (maxwell_dirac_cutoff_projected_eq hm hL (maxwellGaussianSeedFinite L su.2 ω) su.1 z).symm)

/-- The actual two-cutoff determinant expectations converge jointly
to the same ordinary Maxwell partition. All finite seeds and carrier
compressions share one explicitly integrable exponential majorant. -/
theorem maxwell_dirac_joint_cutoff_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    Tendsto (fun su : Finset (MaxwellMomentum × Fin 4) × Finset MaxwellGaussianIndex =>
      ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeedFinite L su.2 ω) su.1 z
        ∂maxwellGaussianMeasure) atTop (nhds (maxwellTransversePartition hm hL z)) := by
  let C := ∑' i, ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseDiracMap hm hL i‖
  have hC : 0 ≤ C := tsum_nonneg fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let Y := fun ω : MaxwellGaussianSample =>
    ∑' j, maxwellGaussianWeight L j * |ω j|
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => Real.exp (C * ‖z‖ * Y ω))
  · exact Eventually.of_forall fun su =>
      ((maxwell_dirac_cutoff_continuous hm hL su.1 z).comp
        (maxwell_gaussian_seed_finite_continuous L su.2)).stronglyMeasurable.aestronglyMeasurable
  · apply Eventually.of_forall
    intro su
    filter_upwards [maxwell_gaussian_seed_ae_summable hL] with ω hω
    exact (maxwell_dirac_cutoff_bound hm hL (maxwellGaussianSeedFinite L su.2 ω) su.1 z).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (maxwell_gaussian_seed_finite_norm_bound L ω hω su.2)
        (mul_nonneg hC (norm_nonneg z))))
  · exact maxwell_gaussian_weighted_absolute_exponential (maxwellGaussianWeight L)
      (fun j => (maxwell_poisson_pos _ _).le) (maxwell_gaussian_weight_summable hL) (C * ‖z‖)
  · exact maxwell_dirac_joint_cutoff_ae_tendsto hm hL z

/-- The concrete compatible finite Maxwell regulator has exactly the
same partition limit. Its photon modes are the retained charged
differences, with all spin/quadrature coordinates and no extra photon
smoothing. No regulator compatibility premise is left unconstructed. -/
theorem maxwell_dirac_compatible_cutoff_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    Tendsto (fun s : Finset (MaxwellMomentum × Fin 4) =>
      ∫ ω, maxwellDiracCutoffDet hm L
        (maxwellGaussianSeedFinite L
          (maxwellRawModeCutoff (maxwellCompatiblePhotonModes s)) ω) s z
        ∂maxwellGaussianMeasure) atTop (nhds (maxwellTransversePartition hm hL z)) := by
  apply (maxwell_dirac_cutoff_expectation_tendsto hm hL z).congr
  intro s
  apply integral_congr_ae
  filter_upwards [maxwell_compatible_photon_cutoff_det_ae_eq hm hL s
    (maxwellCompatiblePhotonModes s) (maxwell_compatible_photon_modes_symmetric s)
    (maxwell_compatible_photon_modes_cover s)] with ω hω
  exact (hω z).symm

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Joint Maxwell cutoff audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.nuclear_basis_projection_varying_tendsto,
    `UV.ExpandedFredholm.linear_nuclear_joint_projection_tendsto,
    `UV.ExpandedFredholm.maxwell_compatible_photon_modes_cover,
    `UV.ExpandedFredholm.maxwell_compatible_photon_modes_symmetric,
    `UV.ExpandedFredholm.maxwell_gaussian_seed_finite_raw_coordinate,
    `UV.ExpandedFredholm.maxwell_gaussian_seed_finite_transverse_coordinate,
    `UV.ExpandedFredholm.maxwell_raw_mode_cutoff_cofinal,
    `UV.ExpandedFredholm.maxwell_compatible_photon_cutoff_matrix_ae_eq,
    `UV.ExpandedFredholm.maxwell_compatible_photon_cutoff_det_ae_eq,
    `UV.ExpandedFredholm.maxwell_gaussian_seed_finite_norm_bound,
    `UV.ExpandedFredholm.maxwell_dirac_joint_cutoff_ae_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_joint_cutoff_expectation_tendsto,
    `UV.ExpandedFredholm.maxwell_dirac_compatible_cutoff_expectation_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing joint Maxwell cutoff root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved joint Maxwell cutoff axiom {dependency}"
  Lean.logInfo m!"Joint Maxwell cutoff roots passed: {roots.size}"
  Lean.logInfo m!"Joint Maxwell cutoff namespace audit passed: {names.length}"
  Lean.logInfo m!"Joint Maxwell cutoff transitive axioms: {state.axioms.toList}"
