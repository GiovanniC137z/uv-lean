import UV.CompletionNeumannMeshTransfer
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! Mesh refinement at a fixed reflecting boundary, followed by the
half-line limit. Readout layers are actual nearest mesh coordinates. -/

noncomputable section
open Matrix Set Filter Real
open scoped Topology BigOperators

namespace UV.NeumannMesh

def spacing (R : ℝ) (N : ℕ) : ℝ := R / ((N : ℝ) + 2)

theorem spacing_positive {R : ℝ} (hR : 0 < R) (N : ℕ) : 0 < spacing R N := by
  unfold spacing
  positivity

theorem spacing_tendsto (R : ℝ) : Tendsto (spacing R) atTop (𝓝 (0 : ℝ)) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem spacing_tendsto_right {R : ℝ} (hR : 0 < R) :
    Tendsto (spacing R) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨spacing_tendsto R,
    Eventually.of_forall (spacing_positive hR)⟩

def layer {R L : ℝ} (hL : 0 < L) (hLR : L < R) (N : ℕ) : Fin (N + 2) := by
  have hR := hL.trans hLR
  refine ⟨Nat.floor (L / spacing R N), (Nat.floor_lt (div_nonneg hL.le (spacing_positive hR N).le)).mpr ?_⟩
  apply (div_lt_iff₀ (spacing_positive hR N)).mpr
  calc
    L < R := hLR
    _ = ((N + 2 : ℕ) : ℝ) * spacing R N := by
      unfold spacing
      push_cast
      field_simp

def position {R L : ℝ} (hL : 0 < L) (hLR : L < R) (N : ℕ) : ℝ :=
  spacing R N * ((layer hL hLR N).val + 1 : ℕ)

theorem position_bounds {R L : ℝ} (hL : 0 < L) (hLR : L < R) (N : ℕ) :
    L ≤ position hL hLR N ∧ position hL hLR N ≤ L + spacing R N := by
  have ha := spacing_positive (hL.trans hLR) N
  have hf := Nat.floor_le (div_nonneg hL.le ha.le)
  have hl := Nat.lt_floor_add_one (L / spacing R N)
  have hl' := (div_lt_iff₀ ha).mp hl
  have hf' := (le_div_iff₀ ha).mp hf
  dsimp [position, layer]
  push_cast
  constructor <;> nlinarith only [hl', hf']

theorem position_tendsto {R L : ℝ} (hL : 0 < L) (hLR : L < R) :
    Tendsto (position hL hLR) atTop (𝓝 L) := by
  have hu : Tendsto (fun N => L + spacing R N) atTop (𝓝 L) := by
    simpa only [add_zero] using tendsto_const_nhds.add (spacing_tendsto R)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun N => (position_bounds hL hLR N).1) (fun N => (position_bounds hL hLR N).2)

def continuumReadout (R L q : ℝ) : ℝ := Real.cosh ((R - L) * q) / Real.cosh (R * q)

theorem solution_eq_continuum_rate {R L : ℝ} (hL : 0 < L) (hLR : L < R)
    (N : ℕ) (q : ℝ) :
    solution N (spacing R N) q ((layer hL hLR N).val + 1) =
      continuumReadout R (position hL hLR N) (rate (spacing R N) q) := by
  have ha := spacing_positive (hL.trans hLR) N
  have hRa : ((N + 2 : ℕ) : ℝ) * spacing R N = R := by
    unfold spacing
    push_cast
    field_simp
  have hbase : ((N + 2 : ℕ) : ℝ) * stepAngle (spacing R N) q =
      R * (stepAngle (spacing R N) q / spacing R N) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff ha.ne').mpr
    nlinarith only [congrArg (fun x => x * stepAngle (spacing R N) q) hRa]
  unfold solution continuumReadout rate position
  rw [hbase, sub_mul]
  congr 3
  field_simp [ha.ne']

theorem mesh_readout_tendsto {R L : ℝ} (hL : 0 < L) (hLR : L < R) (q : ℝ) :
    Tendsto (fun N => solution N (spacing R N) q ((layer hL hLR N).val + 1))
      atTop (𝓝 (continuumReadout R L q)) := by
  have hk := (rate_tendsto q).comp (spacing_tendsto_right (hL.trans hLR))
  have hn := Real.continuous_cosh.continuousAt.tendsto.comp (((tendsto_const_nhds (x := R)).sub (position_tendsto hL hLR)).mul hk)
  have hd := Real.continuous_cosh.continuousAt.tendsto.comp ((tendsto_const_nhds (x := R)).mul hk)
  have h := hn.div hd (Real.cosh_pos (R * q)).ne'
  simpa only [solution_eq_continuum_rate hL hLR, continuumReadout, Function.comp_apply] using h

theorem cosh_ratio_exponential (u v : ℝ) :
    Real.cosh (u - v) / Real.cosh u =
      (Real.exp (-v) + Real.exp v * Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
  have hpow : Real.exp (-2 * u) = ((Real.exp u) ^ 2)⁻¹ := by
    rw [show -2 * u = -(u + u) by ring, Real.exp_neg, Real.exp_add, pow_two]
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_sub, Real.exp_neg (u - v),
    Real.exp_sub, Real.exp_neg u, Real.exp_neg v, hpow]
  have hu := (Real.exp_pos u).ne'
  have hv := (Real.exp_pos v).ne'
  have hd : 1 + ((Real.exp u) ^ 2)⁻¹ ≠ 0 := by positivity
  have hd' : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
  field_simp [hu, hv, hd, hd']

theorem continuumReadout_exponential (R L q : ℝ) :
    continuumReadout R L q =
      (Real.exp (-(L * q)) + Real.exp (L * q) * Real.exp (-2 * (R * q))) /
        (1 + Real.exp (-2 * (R * q))) := by
  rw [continuumReadout, sub_mul]
  exact cosh_ratio_exponential _ _

theorem continuumReadout_zero (R L : ℝ) : continuumReadout R L 0 = 1 := by
  simp [continuumReadout]

theorem continuumReadout_tendsto (L : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun R => continuumReadout R L q) atTop (𝓝 (Real.exp (-(L * q)))) := by
  rcases hq.eq_or_lt with rfl | hq
  · simpa only [continuumReadout_zero, mul_zero, neg_zero, Real.exp_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · have harg : Tendsto (fun R : ℝ => 2 * (R * q)) atTop atTop :=
      (tendsto_id.atTop_mul_const hq).const_mul_atTop (by norm_num)
    have he : Tendsto (fun R : ℝ => Real.exp (-2 * (R * q))) atTop (𝓝 0) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp harg using 1
      ext R
      congr 1
      ring
    have h := ((tendsto_const_nhds (x := Real.exp (-(L * q)))).add ((tendsto_const_nhds (x := Real.exp (L * q))).mul he)).div
      (tendsto_const_nhds.add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [continuumReadout_exponential, mul_zero, add_zero, div_one] using h

theorem cosh_ratio_bound {u v : ℝ} (huv : v ≤ u) :
    Real.cosh (u - v) / Real.cosh u ≤ 2 * Real.exp (-v) := by
  rw [cosh_ratio_exponential]
  have htail : Real.exp (-2 * (u - v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hprod : Real.exp v * Real.exp (-2 * u) =
      Real.exp (-v) * Real.exp (-2 * (u - v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hprod]
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-2 * u))).mpr
  have h := mul_le_mul_of_nonneg_left htail (Real.exp_pos (-v)).le
  have hp : 0 ≤ 2 * Real.exp (-v) * Real.exp (-2 * u) := by positivity
  nlinarith only [h, hp]

theorem continuumReadout_bound {R L q : ℝ} (hLR : L ≤ R) (hq : 0 ≤ q) :
    continuumReadout R L q ≤ 2 * Real.exp (-(L * q)) := by
  rw [continuumReadout, sub_mul]
  exact cosh_ratio_bound (mul_le_mul_of_nonneg_right hLR hq)

end UV.NeumannMesh

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Neumann mesh limits audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NeumannMesh.spacing_positive,
    `UV.NeumannMesh.spacing_tendsto,
    `UV.NeumannMesh.spacing_tendsto_right,
    `UV.NeumannMesh.position_bounds,
    `UV.NeumannMesh.position_tendsto,
    `UV.NeumannMesh.solution_eq_continuum_rate,
    `UV.NeumannMesh.mesh_readout_tendsto,
    `UV.NeumannMesh.cosh_ratio_exponential,
    `UV.NeumannMesh.continuumReadout_exponential,
    `UV.NeumannMesh.continuumReadout_zero,
    `UV.NeumannMesh.continuumReadout_tendsto,
    `UV.NeumannMesh.cosh_ratio_bound,
    `UV.NeumannMesh.continuumReadout_bound]
  for name in roots do
    unless env.contains name do throwError "Missing Neumann mesh limits root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Neumann mesh limits axiom {dependency}"
  Lean.logInfo m!"Neumann mesh limits roots passed: {roots.size}"
  Lean.logInfo m!"Neumann mesh limits namespace audit passed: {names.length}"
  Lean.logInfo m!"Neumann mesh limits transitive axioms: {state.axioms.toList}"
