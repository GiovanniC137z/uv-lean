import UV.CompletionNormalSpinFriedrichs
import UV.ContinueCollarBumpSpectral
import Lean.Util.CollectAxioms

/-! Actual incoming and bump preparations for the repulsive spin heat.
The spectral coordinates are chosen from the constructed compact Green
operator. The bump's mean energy is obtained from the actual differential
operator on its original smooth core, and Jensen is applied to its
derived Parseval weights. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (nonnegativeRadial)
open UV.AdvanceCollarResonanceBump
open scoped Topology InnerProductSpace

namespace UV.NormalSpin

structure PreparationSpectrum {ν : ℝ} (hν : 0 < ν) where
  index : Type
  basis : HilbertBasis index ℝ RealRadialL2
  eigenvalue : index → ℝ
  eigenvector : ∀ i, greenOperator hν (basis i) = eigenvalue i • basis i

theorem preparationSpectrum_nonempty {ν : ℝ} (hν : 0 < ν) :
    Nonempty (PreparationSpectrum hν) := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hν
  exact ⟨⟨ι, b, e, he⟩⟩

def preparationSpectrum {ν : ℝ} (hν : 0 < ν) : PreparationSpectrum hν :=
  Classical.choice (preparationSpectrum_nonempty hν)

def preparationHeat {ν : ℝ} (hν : 0 < ν) (t : ℝ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  realHeat hν (preparationSpectrum hν).basis (preparationSpectrum hν).eigenvalue
    (preparationSpectrum hν).eigenvector t

theorem resonanceIncoming_continuous : Continuous resonanceIncoming := by
  unfold resonanceIncoming
  fun_prop

def preparationIncoming : RealRadialL2 :=
  regularRadial resonanceIncoming resonanceIncoming_continuous

def preparationBump (h : ℝ) : RealRadialL2 :=
  regularRadial (resonanceBump h) (resonance_bump_smooth h).continuous

theorem preparationIncoming_coe :
    ∀ᵐ r ∂radialMeasure, preparationIncoming r = resonanceIncoming r :=
  regularRadial_coe _ _

theorem preparationBump_coe (h : ℝ) :
    ∀ᵐ r ∂radialMeasure, preparationBump h r = resonanceBump h r :=
  regularRadial_coe _ _

theorem regular_radial_real_norm_sq (f : ℝ → ℝ) (hf : Continuous f) :
    ‖regularRadial f hf‖ ^ 2 = ∫ r, f r ^ 2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [regularRadial_coe f hf] with r hr
  simp only [hr, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem preparationIncoming_norm : ‖preparationIncoming‖ = 1 := by
  have h : ‖preparationIncoming‖ ^ 2 = 1 := by
    rw [preparationIncoming, regular_radial_real_norm_sq]
    exact resonance_incoming_normalized
  nlinarith [norm_nonneg preparationIncoming]

theorem preparationBump_norm {h : ℝ} (hh : 0 < h) (h2 : 2 * h ≤ 1) :
    ‖preparationBump h‖ = 1 := by
  have he (r : ℝ) (hr : r ∉ Ioc (0 : ℝ) 1) : resonanceBump h r ^ 2 = 0 := by
    have hR : r ∉ Ioo h (2 * h) :=
      fun hR => hr ⟨hh.trans hR.1, hR.2.le.trans h2⟩
    simp only [resonance_bump_zero_off_support hh hR, zero_pow (by decide : 2 ≠ 0)]
  have hs (r : ℝ) (hr : r ∉ Icc h (2 * h)) : resonanceBump h r ^ 2 = 0 := by
    simp only [resonance_bump_zero_off_support hh
      (fun hR => hr (Ioo_subset_Icc_self hR)), zero_pow (by decide : 2 ≠ 0)]
  have hnorm : ‖preparationBump h‖ ^ 2 = 1 := by
    rw [preparationBump, regular_radial_real_norm_sq]
    change (∫ r in Ioc (0 : ℝ) 1, resonanceBump h r ^ 2) = 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hs, resonance_bump_norm hh]
  nlinarith [norm_nonneg (preparationBump h)]

theorem preparationIncoming_nonnegative : nonnegativeRadial preparationIncoming := by
  filter_upwards [preparationIncoming_coe, ae_restrict_mem measurableSet_Ioc] with r hr hR
  rw [hr]
  unfold resonanceIncoming
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR.1.le _))
    (sub_nonneg.mpr hR.2)

theorem preparationBump_nonnegative (h : ℝ) : nonnegativeRadial (preparationBump h) := by
  filter_upwards [preparationBump_coe h] with r hr
  rw [hr]
  exact resonance_bump_nonnegative h r

theorem preparationBump_pairing {h : ℝ} (hh : 0 < h) (h2 : 2 * h ≤ 1)
    (w : RealRadialL2) :
    ⟪preparationBump h, w⟫_ℝ = ∫ r in Icc h (2 * h), resonanceBump h r * w r := by
  rw [L2.inner_def]
  calc
    _ = ∫ r in Ioc (0 : ℝ) 1, resonanceBump h r * w r := by
      apply integral_congr_ae
      filter_upwards [preparationBump_coe h] with r hr
      change w r * preparationBump h r = resonanceBump h r * w r
      rw [hr, mul_comm]
    _ = ∫ r, resonanceBump h r * w r := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      rw [resonance_bump_zero_off_support hh
        (fun hR => hr ⟨hh.trans hR.1, hR.2.le.trans h2⟩), zero_mul]
    _ = _ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      rw [resonance_bump_zero_off_support hh
        (fun hR => hr (Ioo_subset_Icc_self hR)), zero_mul]

theorem preparationBump_spectral_energy {ι : Type*} {ν h : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (hh : 0 < h) (h2 : 2 * h ≤ 1) :
    HasSum (fun i => (e i)⁻¹ * ⟪b i, preparationBump h⟫_ℝ ^ 2)
      (resonanceEnergy ν (resonanceBump h)) := by
  have H := UV.PositiveInverseForm.inverse_spectral_energy
    (greenOperator hν) (greenOperator_injective hν) (greenOperator_symmetric hν) b e
    (fun i => (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i)).ne') he
    ⟨preparationBump h, radialOperator_test_mem hν _ (resonance_bump_smooth h)
      (resonance_bump_core hh h2)⟩
  have hE := radialOperator_test_energy hν _ (resonance_bump_smooth h)
    (resonance_bump_core hh h2)
  change _ = resonanceEnergy ν (resonanceBump h) at hE
  exact hE ▸ H

/-- Jensen for the actual spin heat and the actual compact smooth bump.
Both the probability weights and their finite mean energy are derived. -/
theorem preparationBump_jensen {ι : Type*} {ν h t : ℝ} (hν : 0 < ν)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (hh : 0 < h) (h2 : 2 * h ≤ 1) (ht : 0 ≤ t) :
    Real.exp (-t * resonanceEnergy ν (resonanceBump h)) ≤
      ⟪preparationBump h, realHeat hν b e he t (preparationBump h)⟫_ℝ := by
  have hv := preparationBump_norm hh h2
  have hunit : HasSum (fun i => ⟪b i, preparationBump h⟫_ℝ ^ 2) 1 := by
    have H := b.hasSum_inner_mul_inner (preparationBump h) (preparationBump h)
    rw [real_inner_self_eq_norm_sq, hv, one_pow] at H
    convert H using 1
    funext i
    rw [real_inner_comm (preparationBump h) (b i), pow_two]
  have hform := preparationBump_spectral_energy hν b e he hh h2
  have hJ := UV.CollarEigenmode.discrete_heat_jensen (fun i => (e i)⁻¹)
    (fun i => ⟪b i, preparationBump h⟫_ℝ ^ 2) ht
    (fun i => (inv_pos.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i))).le)
    (fun _ => sq_nonneg _) hunit hform.summable
  rw [hform.tsum_eq] at hJ
  have hheat := UV.ExpandedRadialOperator.spectralHeat_energy b
    (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr
      (greenOperator_eigenvalue_positive hν (b.orthonormal.ne_zero i) (he i))).le)
    t (preparationBump h)
  have hread : (∑' i, Real.exp (-t * (e i)⁻¹) * ⟪b i, preparationBump h⟫_ℝ ^ 2) =
      ⟪preparationBump h, realHeat hν b e he t (preparationBump h)⟫_ℝ := by
    simpa only [UV.ExpandedRadialOperator.heatCoefficient_of_nonneg _ ht,
      neg_mul, HilbertBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs,
      RCLike.re_to_real, real_inner_comm, realHeat] using hheat.tsum_eq
  exact hJ.trans_eq hread

theorem preparationHeat_nonnegative {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (preparationHeat hν t f) :=
  realHeat_nonnegative hν _ _ _ ht f hf

theorem preparationHeat_order {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (f g : RealRadialL2) (hfg : nonnegativeRadial (g - f)) :
    nonnegativeRadial (preparationHeat hν t g - preparationHeat hν t f) := by
  simpa only [map_sub] using preparationHeat_nonnegative hν ht (g - f) hfg

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual spin preparation audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.preparationSpectrum_nonempty,
    `UV.NormalSpin.resonanceIncoming_continuous,
    `UV.NormalSpin.preparationIncoming_coe,
    `UV.NormalSpin.preparationBump_coe,
    `UV.NormalSpin.regular_radial_real_norm_sq,
    `UV.NormalSpin.preparationIncoming_norm,
    `UV.NormalSpin.preparationBump_norm,
    `UV.NormalSpin.preparationIncoming_nonnegative,
    `UV.NormalSpin.preparationBump_nonnegative,
    `UV.NormalSpin.preparationBump_pairing,
    `UV.NormalSpin.preparationBump_spectral_energy,
    `UV.NormalSpin.preparationBump_jensen,
    `UV.NormalSpin.preparationHeat_nonnegative,
    `UV.NormalSpin.preparationHeat_order]
  for name in roots do
    unless env.contains name do throwError "Missing actual spin preparation root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual spin preparation axiom {dependency}"
  Lean.logInfo m!"Actual spin preparation roots passed: {roots.size}"
  Lean.logInfo m!"Actual spin preparation namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual spin preparation transitive axioms: {state.axioms.toList}"
