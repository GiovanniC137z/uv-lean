import UV.CompletionNormalSpinComparison
import UV.ExpandedTorusDeterminantEnvelope
import Lean.Util.CollectAxioms

/-! Fixed-charge finiteness for the literal torus determinant weight.

The scalar weighted heat map is the actual previously constructed
Hilbert-Schmidt map for the convergent torus product. Restricting it to
real vectors gives the real scalar L2 bound. Actual spin heat domination
then gives weighted L2 membership and finite vacuum mass at every
positive charge and time, with no determinant-envelope premise.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (nonnegativeRadial realRadialHeat complexEmbed complexEmbed_coe
  complexRadialHeat_complexEmbed)
open UV.ExpandedTorusDeterminant (MomentumSpace torusWeight)
open scoped Topology ENNReal InnerProductSpace

namespace UV.NormalSpin

theorem scalar_torus_weighted_real_heat_memLp {ι : Type*} {c m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hc : 0 < c) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, UV.CollarEigenmode.greenOperator hc (b i) = e i • b i)
    (N : ℝ) (f : RealRadialL2) :
    MemLp (fun r => sqrt (torusWeight B m κ N r) * realRadialHeat hc b e he t f r)
      2 radialMeasure := by
  obtain ⟨T, hT, _hSum, _hInjective, _hTrace⟩ :=
    UV.ExpandedTorusDeterminant.exists_torus_bare_collar (m := m) B hc hκ ht b e he N
  have hW : AEStronglyMeasurable (fun r => sqrt (torusWeight B m κ N r)) radialMeasure :=
    continuous_sqrt.comp_aestronglyMeasurable
      (UV.ExpandedTorusDeterminant.torusWeight_aestronglyMeasurable B m N hκ)
  apply (Lp.memLp (T (complexEmbed f))).of_le
    (hW.mul (Lp.aestronglyMeasurable (realRadialHeat hc b e he t f)))
  filter_upwards [hT (complexEmbed f), complexEmbed_coe (realRadialHeat hc b e he t f)]
    with r hTr hEmb
  rw [complexRadialHeat_complexEmbed] at hTr
  rw [hTr, hEmb]
  simpa only [Pi.mul_apply, norm_mul, Complex.norm_real] using
    (le_refl (‖sqrt (torusWeight B m κ N r)‖ * ‖realRadialHeat hc b e he t f r‖))

/-- Actual spin evolution with the literal convergent torus product is
weighted-square-integrable for every fixed nonzero positive charge.
The scalar comparison basis is constructed inside the proof. -/
theorem actual_torus_weighted_spin_heat_memLp {ι : Type*} {ν m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (N : ℝ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    MemLp (fun r => sqrt (torusWeight B m κ N r) * realHeat hν b e he t f r)
      2 radialMeasure := by
  have hc : 0 < ν/3 := div_pos hν (by norm_num)
  obtain ⟨ι₀, b₀, e₀, he₀⟩ := UV.CollarEigenmode.greenOperator_eigenbasis hc
  have hS := scalar_torus_weighted_real_heat_memLp (m := m) B hc hκ ht b₀ e₀ he₀ N f
  have hW : AEStronglyMeasurable (fun r => sqrt (torusWeight B m κ N r)) radialMeasure :=
    continuous_sqrt.comp_aestronglyMeasurable
      (UV.ExpandedTorusDeterminant.torusWeight_aestronglyMeasurable B m N hκ)
  apply hS.of_le_mul (c := exp (t*scalarShift ν))
    (hW.mul (Lp.aestronglyMeasurable (realHeat hν b e he t f)))
  filter_upwards [actual_heat_scalar_domination hν hc (by ring : 3*(ν/3)=ν)
    b₀ e₀ he₀ b e he ht f hf,
    UV.ExpandedRadialOperator.realRadialHeat_nonnegative hc b₀ e₀ he₀ ht f hf]
    with r hr hs
  simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg hr.1, Real.norm_of_nonneg hs]
  calc
    _ ≤ sqrt (torusWeight B m κ N r) *
        (exp (t*scalarShift ν) * realRadialHeat hc b₀ e₀ he₀ t f r) :=
      mul_le_mul_of_nonneg_left hr.2 (sqrt_nonneg _)
    _ = _ := by ring

theorem actual_torus_spin_vacuum_integrable {ι : Type*} {ν m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (N : ℝ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    Integrable (fun r => torusWeight B m κ N r * (realHeat hν b e he t f r)^2)
      radialMeasure := by
  apply (actual_torus_weighted_spin_heat_memLp B hν hκ ht b e he N f hf).integrable_sq.congr
  filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
  rw [mul_pow, sq_sqrt (UV.ExpandedTorusDeterminant.torusWeight_positive B hκ hr.1).le]

/-- The nonnegative extended integral of the actual weighted response
is finite, so no totalized Bochner integral is concealing divergence. -/
theorem actual_torus_spin_vacuum_finite {ι : Type*} {ν m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (N : ℝ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    (∫⁻ r, ENNReal.ofReal (torusWeight B m κ N r * (realHeat hν b e he t f r)^2)
      ∂radialMeasure) < ⊤ := by
  have hi := actual_torus_spin_vacuum_integrable (m := m) B hν hκ ht b e he N f hf
  have hn : ∀ᵐ r ∂radialMeasure,
      0 ≤ torusWeight B m κ N r * (realHeat hν b e he t f r)^2 := by
    filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact mul_nonneg (UV.ExpandedTorusDeterminant.torusWeight_positive B hκ hr.1).le
      (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_lt_top

theorem exists_torus_weighted_spin_state {ι : Type*} {ν m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hν : 0 < ν) (hκ : 0 < κ) (ht : 0 < t)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (N : ℝ) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    ∃ w : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      w r = sqrt (torusWeight B m κ N r) * realHeat hν b e he t f r := by
  have h := actual_torus_weighted_spin_heat_memLp (m := m) B hν hκ ht b e he N f hf
  exact ⟨h.toLp _, h.coeFn_toLp⟩

theorem torus_weighted_spin_state_norm_sq {ι : Type*} {ν m κ t : ℝ}
    (B : MomentumSpace ≃L[ℝ] MomentumSpace) (hν : 0 < ν) (hκ : 0 < κ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hν (b i) = e i • b i)
    (N : ℝ) (f w : RealRadialL2)
    (hw : ∀ᵐ r ∂radialMeasure,
      w r = sqrt (torusWeight B m κ N r) * realHeat hν b e he t f r) :
    ‖w‖^2 = ∫ r, torusWeight B m κ N r * (realHeat hν b e he t f r)^2 ∂radialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr hs
  change w r * w r = _
  rw [hr]
  calc
    _ = (sqrt (torusWeight B m κ N r))^2 * (realHeat hν b e he t f r)^2 := by ring
    _ = _ := by rw [sq_sqrt (UV.ExpandedTorusDeterminant.torusWeight_positive B hκ hs.1).le]

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin actual weighted finiteness audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.scalar_torus_weighted_real_heat_memLp,
    `UV.NormalSpin.actual_torus_weighted_spin_heat_memLp,
    `UV.NormalSpin.actual_torus_spin_vacuum_integrable,
    `UV.NormalSpin.actual_torus_spin_vacuum_finite,
    `UV.NormalSpin.exists_torus_weighted_spin_state,
    `UV.NormalSpin.torus_weighted_spin_state_norm_sq]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin weighted finiteness root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin weighted finiteness axiom {dependency}"
  Lean.logInfo m!"Normal spin weighted finiteness roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin weighted finiteness namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin weighted finiteness transitive axioms: {state.axioms.toList}"
