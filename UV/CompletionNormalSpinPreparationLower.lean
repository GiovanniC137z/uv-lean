import UV.CompletionNormalSpinPreparation
import UV.AdvanceCollarResonanceHeat
import Lean.Util.CollectAxioms

/-! The small-charge lower bound for the actual spin preparation.
All order statements use the almost-everywhere order on L². The heat,
its probability weights, and the incoming vector are constructed in
CompletionNormalSpinPreparation; no spectral-law or heat-order premise
is inserted into the physical vacuum statement.
-/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (nonnegativeRadial)
open UV.AdvanceCollarResonanceBump UV.AdvanceCollarResonanceScale
open UV.AdvanceCollarResonanceHeat (resonanceVacuum)
open UV.ResumeCollarSpectral (durationLog)
open scoped Topology ENNReal InnerProductSpace

namespace UV.NormalSpin

theorem nonnegative_radial_inner (f g : RealRadialL2)
    (hf : nonnegativeRadial f) (hg : nonnegativeRadial g) :
    0 ≤ ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hf, hg] with r hfr hgr
  change 0 ≤ g r * f r
  exact mul_nonneg hgr hfr

theorem preparation_pairing_lower {ν t h a : ℝ} (hν : 0 < ν)
    (ht : 0 < t) (hh : 0 < h) (h2 : 2 * h ≤ 1) (ha : 0 ≤ a)
    (hdom : ∀ r ∈ Ioc (0 : ℝ) 1,
      a * resonanceBump h r ≤ resonanceIncoming r) :
    a * Real.exp (-t * resonanceEnergy ν (resonanceBump h)) ≤
      ⟪preparationBump h, preparationHeat hν t preparationIncoming⟫_ℝ := by
  have hin : nonnegativeRadial (preparationIncoming - a • preparationBump h) := by
    filter_upwards [Lp.coeFn_sub preparationIncoming (a • preparationBump h),
      Lp.coeFn_smul a (preparationBump h), preparationIncoming_coe,
      preparationBump_coe h, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
      with r hsub hsmul hi hb hr
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hi, hb]
    exact sub_nonneg.mpr (hdom r hr)
  have ho := preparationHeat_order hν ht (a • preparationBump h) preparationIncoming hin
  have hp := nonnegative_radial_inner (preparationBump h)
    (preparationHeat hν t preparationIncoming - preparationHeat hν t (a • preparationBump h))
    (preparationBump_nonnegative h) ho
  rw [map_smul, inner_sub_right, real_inner_smul_right] at hp
  have hj := preparationBump_jensen hν (preparationSpectrum hν).basis
    (preparationSpectrum hν).eigenvalue (preparationSpectrum hν).eigenvector hh h2 ht.le
  change Real.exp (-t * resonanceEnergy ν (resonanceBump h)) ≤
    ⟪preparationBump h, preparationHeat hν t (preparationBump h)⟫_ℝ at hj
  exact (mul_le_mul_of_nonneg_left hj ha).trans (sub_nonneg.mp hp)

/-- The localized weighted norm bound for an actual L² vector.
Almost-everywhere positivity suffices; no special pointwise representative
of the propagated heat vector is required. -/
theorem preparation_weighted_norm_ge_pairing {h z y : ℝ}
    (hh : 0 < h) (h2 : 2 * h ≤ 1) (hz : 0 ≤ z) (hy : 0 ≤ y)
    {Z : ℝ → ℝ} (w : RealRadialL2) (hw : nonnegativeRadial w)
    (hZ : ∀ r ∈ Icc h (2 * h), z ≤ Z r)
    (hpair : y ≤ ⟪preparationBump h, w⟫_ℝ) :
    ENNReal.ofReal (z * y ^ (2 : ℕ)) ≤ resonanceVacuum Z w := by
  rw [preparationBump_pairing hh h2] at hpair
  let S := Icc h (2 * h)
  let μ := volume.restrict S
  have hS : S ⊆ Ioc (0 : ℝ) 1 := fun _ hr => ⟨hh.trans_le hr.1, hr.2.trans h2⟩
  have hbcont := (resonance_bump_smooth h).continuous
  have hbi : Integrable (fun r => resonanceBump h r ^ (2 : ℕ)) μ :=
    (hbcont.pow 2).integrableOn_Icc
  have hb : MemLp (resonanceBump h) 2 μ :=
    (memLp_two_iff_integrable_sq hbcont.aestronglyMeasurable).mpr hbi
  have hwl : MemLp w 2 μ :=
    MemLp.mono_measure (Measure.restrict_mono hS le_rfl) (Lp.memLp w)
  have hwi : Integrable (fun r => w r ^ (2 : ℕ)) μ := hwl.integrable_sq
  have hw₀ : 0 ≤ᵐ[μ] w := ae_restrict_of_ae_restrict_of_subset hS hw
  have hhld := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (resonance_bump_nonnegative h)) hw₀
    (by simpa using hb) (by simpa using hwl)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hhld
  change (∫ r in Icc h (2 * h), resonanceBump h r * w r) ≤
    Real.sqrt (∫ r in Icc h (2 * h), resonanceBump h r ^ (2 : ℕ)) *
      Real.sqrt (∫ r in Icc h (2 * h), w r ^ (2 : ℕ)) at hhld
  rw [resonance_bump_norm hh, Real.sqrt_one, one_mul] at hhld
  have hsi : 0 ≤ ∫ r in Icc h (2 * h), w r ^ (2 : ℕ) :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hsq := (sq_le_sq₀ hy (Real.sqrt_nonneg _)).mpr (hpair.trans hhld)
  rw [Real.sq_sqrt hsi] at hsq
  have hzI : Integrable (fun r => z * w r ^ (2 : ℕ)) μ := hwi.const_mul z
  calc
    _ ≤ ENNReal.ofReal (∫ r in Icc h (2 * h), z * w r ^ (2 : ℕ)) := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq hz)
    _ = ∫⁻ r in Icc h (2 * h), ENNReal.ofReal (z * w r ^ (2 : ℕ)) :=
      ofReal_integral_eq_lintegral_ofReal hzI
        (Filter.Eventually.of_forall fun _ => mul_nonneg hz (sq_nonneg _))
    _ ≤ ∫⁻ r in Icc h (2 * h), ENNReal.ofReal (Z r * w r ^ (2 : ℕ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (s := S) measurableSet_Icc] with r hr
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hZ r hr) (sq_nonneg _))
    _ ≤ resonanceVacuum Z w := lintegral_mono_set hS

def preparedVector (ν t : ℝ) : RealRadialL2 :=
  if hν : 0 < ν then preparationHeat hν t preparationIncoming else 0

def preparedVacuum (Z : ℝ → ℝ) (t ν : ℝ) : ℝ≥0∞ :=
  resonanceVacuum Z (preparedVector ν t)

theorem preparedVector_of_positive {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    preparedVector ν t = preparationHeat hν t preparationIncoming := by
  simp only [preparedVector, dif_pos hν]

theorem preparedVacuum_of_positive {ν : ℝ} (hν : 0 < ν) (Z : ℝ → ℝ) (t : ℝ) :
    preparedVacuum Z t ν = resonanceVacuum Z (preparationHeat hν t preparationIncoming) := by
  rw [preparedVacuum, preparedVector_of_positive hν]

set_option maxHeartbeats 650000 in
/-- The literal optimized small-charge estimate, with the actual spin
heat acting on the fixed normalized incoming vector. The sole weight
premise is its explicit determinant growth; the following source module
derives that premise for the literal torus product. -/
theorem actual_prepared_vacuum_lower {A t : ℝ} (hA : 0 < A) (ht : 0 < t)
    {Z : ℝ → ℝ} (hZ : ∀ r ∈ Ioc 0 1,
      Real.exp (A / r ^ (2 : ℕ) * durationLog r ^ (3 : ℕ)) ≤ Z r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (c * resonanceScale ν)) ≤ preparedVacuum Z t ν := by
  obtain ⟨B, hB, hE⟩ := resonance_bump_energy_bound
  obtain ⟨d, hd, hdom⟩ := resonance_bump_incoming_dominance
  obtain ⟨K, c, _hK, hc, hopt⟩ := resonance_bump_lower_scale hA hB (sq_pos_of_pos hd) ht
  refine ⟨c, hc, ?_⟩
  filter_upwards [hopt, self_mem_nhdsWithin] with ν hv hν
  have hν0 : 0 < ν := hν
  let h := resonanceRadius K ν
  have hh : 0 < h := hv.1
  have h2 : 2 * h ≤ 1 := hv.2.1
  let a := d * (h ^ (4 : ℕ) * Real.sqrt h)
  have ha : 0 ≤ a := by positivity
  let D := d ^ (2 : ℕ) * h ^ (9 : ℕ)
  have hD : 0 < D := by positivity
  have haD : a ^ (2 : ℕ) = D := by
    unfold a D
    rw [mul_pow, mul_pow, Real.sq_sqrt hh.le, ← pow_mul]
    ring
  let E := resonanceEnergy ν (resonanceBump h)
  let Emax := B * ((h ^ (2 : ℕ))⁻¹ + ν ^ (2 : ℕ) / h ^ (8 : ℕ) + ν / h ^ (5 : ℕ))
  have hEE : E ≤ Emax := (hE ν h hν0.le hh h2).2
  let z := Real.exp (c * resonanceScale ν + 2 * t * Emax - Real.log D)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hzl (r : ℝ) (hr : r ∈ Icc h (2 * h)) : z ≤ Z r := by
    refine (Real.exp_le_exp.mpr ?_).trans (hZ r ⟨hh.trans_le hr.1, hr.2.trans h2⟩)
    have hscale : c * resonanceScale ν ≤ Real.log D +
        A / r ^ (2 : ℕ) * durationLog r ^ (3 : ℕ) - 2 * t * Emax := by
      simpa only [D, h, Emax, mul_assoc] using hv.2.2 r hr
    linarith only [hscale]
  have hrp : a * Real.exp (-t * E) ≤
      ⟪preparationBump h, preparationHeat hν0 t preparationIncoming⟫_ℝ :=
    preparation_pairing_lower hν0 ht hh h2 ha (hdom h hh h2)
  have hExp : Real.exp (c * resonanceScale ν) ≤ z * (a * Real.exp (-t * E)) ^ (2 : ℕ) := by
    calc
      _ = z * (D * Real.exp (-2 * t * Emax)) := by
        have hDexp : D * Real.exp (-2 * t * Emax) = Real.exp (Real.log D - 2 * t * Emax) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hD]
          congr 2
          ring
        unfold z
        rw [hDexp, ← Real.exp_add]
        congr 1
        ring
      _ ≤ z * (D * Real.exp (-2 * t * E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hEE (by linarith))) hD.le) hz
      _ = _ := by
        rw [mul_pow, haD, ← Real.exp_nat_mul]
        congr 3
        norm_num
        ring
  rw [preparedVacuum_of_positive hν0]
  exact (ENNReal.ofReal_le_ofReal hExp).trans
    (preparation_weighted_norm_ge_pairing hh h2 hz (mul_nonneg ha (Real.exp_nonneg _))
      (preparationHeat hν0 t preparationIncoming)
      (preparationHeat_nonnegative hν0 ht preparationIncoming preparationIncoming_nonnegative)
      hzl hrp)

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual spin lower-bound audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.nonnegative_radial_inner,
    `UV.NormalSpin.preparation_pairing_lower,
    `UV.NormalSpin.preparation_weighted_norm_ge_pairing,
    `UV.NormalSpin.preparedVector_of_positive,
    `UV.NormalSpin.preparedVacuum_of_positive,
    `UV.NormalSpin.actual_prepared_vacuum_lower]
  for name in roots do
    unless env.contains name do throwError "Missing actual spin lower-bound root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual spin lower-bound axiom {dependency}"
  Lean.logInfo m!"Actual spin lower-bound roots passed: {roots.size}"
  Lean.logInfo m!"Actual spin lower-bound namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual spin lower-bound transitive axioms: {state.axioms.toList}"
