import UV.CompletionWeightedRadialFundamental
import Mathlib.Topology.Algebra.Order.Field
import Lean.Util.CollectAxioms

/-! The source profile bound sends the singular tip to infinite clock.

The lower bound below follows from the literal inequality f(r)≤A r³.
It supplies the missing endpoint fact for the half-line image Green
kernel. The finite-action derivation of that profile inequality and the
weighted form closure remain distinct obligations.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV.WeightedRadial

private theorem inverse_cube_primitive {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ => -(2 * A)⁻¹ * (s⁻¹) ^ 2) ((A * x ^ 3)⁻¹) x := by
  convert (((hasDerivAt_id x).inv hx.ne').pow 2).const_mul (-(2 * A)⁻¹) using 1
  simp only [Pi.inv_apply, id_eq]
  field_simp [hA.ne', hx.ne']
  ring_nf
  simp [hx.ne']

private theorem inverse_cube_interval_integrable {A : ℝ} (hA : 0 < A)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ => (A * s ^ 3)⁻¹) volume r 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr.2]
  exact (continuousOn_const.mul (continuousOn_id.pow 3)).inv₀
    fun s hs => mul_ne_zero hA.ne' (pow_ne_zero 3 (hr.1.trans_le hs.1).ne')

theorem inverse_cube_interval_integral {A : ℝ} (hA : 0 < A)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in r..(1 : ℝ), (A * s ^ 3)⁻¹) = ((r⁻¹) ^ 2 - 1) / (2 * A) := by
  have hd : ∀ x ∈ uIcc r 1,
      HasDerivAt (fun s : ℝ => -(2 * A)⁻¹ * (s⁻¹) ^ 2) ((A * x ^ 3)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hr.2] at hx
    exact inverse_cube_primitive hA (hr.1.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (inverse_cube_interval_integrable hA hr)]
  simp only [inv_one, one_pow]
  ring

/-- This is an explicit quantitative lower bound for the actual
integral clock, not an assumed endpoint divergence. -/
theorem profileClock_lower_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {A : ℝ} (hA : 0 < A)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ A * r ^ 3)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ((r⁻¹) ^ 2 - 1) / (2 * A) ≤ profileClock f r := by
  rw [profileClock, if_pos hr.1, ← inverse_cube_interval_integral hA hr]
  apply intervalIntegral.integral_mono_on hr.2 (inverse_cube_interval_integrable hA hr)
    (profile_inverse_intervalIntegrable f hf hpos hr.1)
  intro s hs
  have hsp : 0 < s := hr.1.trans_le hs.1
  simpa only [one_div] using
    one_div_le_one_div_of_le (hpos s hsp) (hbound s ⟨hsp, hs.2⟩)

/-- The shrinking source radius makes the transformed interval an
actual half-line. A merely positive profile would not imply this. -/
theorem profileClock_tip_tendsto (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {A : ℝ} (hA : 0 < A)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ A * r ^ 3) :
    Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop := by
  have hp : Tendsto (fun r : ℝ => (r⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hs : Tendsto (fun r : ℝ => (r⁻¹) ^ 2 - 1) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) hp
  have hb := hs.atTop_div_const (by positivity : 0 < 2 * A)
  apply tendsto_atTop_mono' _ _ hb
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hsmall
  exact profileClock_lower_bound f hf hpos hA hbound ⟨hr, (show r < 1 from hsmall).le⟩

theorem leftSolution_tip_tendsto (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ A * r ^ 3) :
    Tendsto (leftSolution f c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := (profileClock_tip_tendsto f hf hpos hA hbound).const_mul_atTop_of_neg
    (neg_lt_zero.mpr hc)
  simpa only [leftSolution, Function.comp_def] using Real.tendsto_exp_atBot.comp ht

theorem imageGreen_tip_tendsto (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {A c s : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hs : 0 < s)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ A * r ^ 3) :
    Tendsto (fun r => dirichletImageGreen c (profileClock f r) (profileClock f s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hl := ((leftSolution_tip_tendsto f hf hpos hA hc hbound).mul_const
    (rightSolution f c s)).div_const (2 * c)
  simp only [zero_mul, zero_div] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with r hr hrs
  exact (imageGreen_eq_fundamental_product f hf hpos c hr hs (show r < s from hrs).le).symm

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial tip audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.inverse_cube_interval_integral,
    `UV.WeightedRadial.profileClock_lower_bound,
    `UV.WeightedRadial.profileClock_tip_tendsto,
    `UV.WeightedRadial.leftSolution_tip_tendsto,
    `UV.WeightedRadial.imageGreen_tip_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial tip root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial tip axiom {dependency}"
  Lean.logInfo m!"Weighted radial tip roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial tip namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial tip transitive axioms: {state.axioms.toList}"
