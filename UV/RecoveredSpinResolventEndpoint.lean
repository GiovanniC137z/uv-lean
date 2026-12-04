import UV.CompletionNormalSpinPreparationLower
import UV.RecoveredSpinGreenContinuity
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Positive radial Green operators give a charge-continuous resolvent and a measurable heat preparation. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open UV.CollarEigenmode (RealRadialL2)
open UV.NormalSpin UV.ExpandedRadialOperator UV.Continuation.GreenContinuity
namespace UV.Continuation.SpinEndpoint

local instance : MeasurableSpace RealRadialL2 := borel _
local instance : BorelSpace RealRadialL2 := ⟨rfl⟩

abbrev Charge := Ioi (0 : ℝ)

def G (q : Charge) : RealRadialL2 →L[ℝ] RealRadialL2 := greenOperator q.property

def R (q : Charge) (s : ℝ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  realResolvent q.property (preparationSpectrum q.property).basis
    (preparationSpectrum q.property).eigenvalue (preparationSpectrum q.property).eigenvector s

theorem green_continuous : Continuous G := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp
    ((kernel_square_tendsto q.property).comp continuous_subtype_val.continuousAt.tendsto)
  rw [Real.sqrt_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun p => green_difference_norm_le p.property q.property) h

theorem resolvent_contracts (q : Charge) (s : ℝ) (f : RealRadialL2) :
    ‖R q s f‖ ≤ ‖f‖ := by
  unfold R realResolvent spectralResolvent
  exact spectralMultiplier_norm _ _ _ f

theorem resolvent_equation (q : Charge) {s : ℝ} (hs : 0 < s) (f : RealRadialL2) :
    G q (f - R q s f) = s • R q s f := by
  have h := realResolvent_green_identity q.property (preparationSpectrum q.property).basis
    (preparationSpectrum q.property).eigenvalue (preparationSpectrum q.property).eigenvector hs f
  change G q (s⁻¹ • (f - R q s f)) = R q s f at h
  rw [map_smul] at h
  have he := congrArg (fun x : RealRadialL2 => s • x) h
  simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using he

theorem shifted_green_coercive (q : Charge) {s : ℝ} (_hs : 0 < s) (x : RealRadialL2) :
    s * ‖x‖ ≤ ‖G q x + s • x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner : s * ‖x‖^2 ≤ ⟪G q x + s • x, x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (greenOperator_nonnegative q.property x)
  have hc : ⟪G q x + s • x, x⟫_ℝ ≤ ‖G q x + s • x‖ * ‖x‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (G q x + s • x) x)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    s * ‖x‖ * ‖x‖ = s * ‖x‖^2 := by ring
    _ ≤ _ := hinner.trans hc

/-- A two-operator comparison using only positivity of the first Green
operator and contraction of the second resolvent. -/
theorem resolvent_difference_bound (p q : Charge) {s : ℝ} (hs : 0 < s) :
    ‖R p s - R q s‖ ≤ (2 / s) * ‖G p - G q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let x := R p s f - R q s f
  let y := f - R q s f
  have he : G p x + s • x = (G p - G q) y := by
    have hp := resolvent_equation p hs f
    have hq := resolvent_equation q hs f
    change G p (R p s f - R q s f) + s • (R p s f - R q s f) =
      G p (f - R q s f) - G q (f - R q s f)
    rw [map_sub] at hp hq
    have hp' : G p f = G p (R p s f) + s • R p s f := by
      rw [← hp]
      abel
    have hq' : G q f = G q (R q s f) + s • R q s f := by
      rw [← hq]
      abel
    simp only [map_sub, smul_sub]
    rw [hp', hq']
    abel
  have hy : ‖y‖ ≤ 2 * ‖f‖ := by
    exact (norm_sub_le _ _).trans (by linarith [resolvent_contracts q s f])
  have hb : s * ‖x‖ ≤ ‖G p - G q‖ * (2 * ‖f‖) := by
    calc
      _ ≤ ‖G p x + s • x‖ := shifted_green_coercive p hs x
      _ = ‖(G p - G q) y‖ := congrArg norm he
      _ ≤ ‖G p - G q‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  change ‖x‖ ≤ _
  calc
    ‖x‖ ≤ (‖G p - G q‖ * (2 * ‖f‖)) / s :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm s ‖x‖] using hb)
    _ = (2 / s) * ‖G p - G q‖ * ‖f‖ := by ring

/-- The preceding comparison and Green continuity imply operator norm
continuity, with no measurable choice of eigenvectors. -/
theorem resolvent_continuous {s : ℝ} (hs : 0 < s) : Continuous (fun q : Charge => R q s) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hg := tendsto_iff_norm_sub_tendsto_zero.mp (green_continuous.continuousAt (x := q)).tendsto
  have h := (tendsto_const_nhds (x := (2 / s))).mul hg
  simp only [mul_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun p => resolvent_difference_bound p q hs) h

def eulerApprox (t : ℝ) (n : ℕ) (q : Charge) : RealRadialL2 :=
  (R q (t / (n+1)))^[n+1] preparationIncoming

theorem euler_continuous {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (eulerApprox t n) := by
  have hR := resolvent_continuous (s := t / (n+1)) (by positivity)
  have h : ∀ k : ℕ, Continuous (fun q : Charge => (R q (t / (n+1)))^[k] preparationIncoming) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hR.clm_apply ih
  exact h (n+1)

theorem heat_measurable_positive {t : ℝ} (ht : 0 < t) :
    Measurable (fun q : Charge => preparationHeat q.property t preparationIncoming) := by
  apply measurable_of_tendsto_metrizable' (f := eulerApprox t) (atTop : Filter ℕ)
    (fun n => (euler_continuous ht n).measurable)
  apply tendsto_pi_nhds.mpr
  intro q
  have h := realHeat_euler_limit q.property (preparationSpectrum q.property).basis
    (preparationSpectrum q.property).eigenvalue (preparationSpectrum q.property).eigenvector ht.le
    preparationIncoming
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, eulerApprox, R, preparationHeat] using h.comp (tendsto_add_atTop_nat 1)

private def positiveCharge (ν : ℝ) : Charge :=
  ⟨if 0 < ν then ν else (1 : ℝ), by
    split_ifs with h
    · exact h
    · exact (zero_lt_one : (0:ℝ) < 1)⟩

private theorem positiveCharge_measurable : Measurable positiveCharge := by
  exact ((measurable_id : Measurable (id : ℝ → ℝ)).ite measurableSet_Ioi measurable_const).subtype_mk

theorem preparedVector_measurable {t : ℝ} (ht : 0 < t) : Measurable (fun ν => preparedVector ν t) := by
  classical
  have h : Measurable (fun ν : ℝ => if 0 < ν then preparationHeat (positiveCharge ν).property t preparationIncoming else (0 : RealRadialL2)) := ((heat_measurable_positive ht).comp positiveCharge_measurable).ite
    (measurableSet_Ioi (a := (0 : ℝ))) (measurable_const (a := (0 : RealRadialL2)))
  convert h using 1
  funext ν
  by_cases hν : 0 < ν <;> simp [preparedVector, positiveCharge, hν]

end UV.Continuation.SpinEndpoint

run_cmd do
  if ← Lean.MonadLog.hasErrors then throwError "Spin endpoint errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.Continuation.SpinEndpoint.green_continuous,
    `UV.Continuation.SpinEndpoint.resolvent_contracts,
    `UV.Continuation.SpinEndpoint.resolvent_equation,
    `UV.Continuation.SpinEndpoint.shifted_green_coercive,
    `UV.Continuation.SpinEndpoint.resolvent_difference_bound,
    `UV.Continuation.SpinEndpoint.resolvent_continuous,
    `UV.Continuation.SpinEndpoint.euler_continuous,
    `UV.Continuation.SpinEndpoint.heat_measurable_positive,
    `UV.Continuation.SpinEndpoint.preparedVector_measurable]
  for name in roots do
    unless env.contains name do throwError "Missing spin endpoint root {name}"
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for name in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains name do
      throwError "Unapproved spin endpoint dependency {name}"
  Lean.logInfo m!"Spin endpoint audited roots: {roots.size}"
