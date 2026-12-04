import UV.CompletionNormalSpinSmoothing
import UV.CompletionNormalSpinLocalization
import Lean.Util.CollectAxioms

/-! Endpoint bounds for the actual spin Green response.

The explicit kernel is at most r at the singular tip. Near the regular
endpoint its right fundamental solution is bounded by a constant times
1-r. These bounds apply to every L2 forcing and therefore to every
actual nonzero Green eigenmode. No form-domain or energy assumption is
used to obtain the endpoint estimates needed for cutoff approximation.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.NormalSpin

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def outerConstant (ν : ℝ) : ℝ :=
  max 2 (growth ν (1 / 2) * weight ν 1 / normalization ν)

theorem outerConstant_two_le (ν : ℝ) : 2 ≤ outerConstant ν := le_max_left _ _

theorem growth_antitone {ν r s : ℝ} (hν : 0 < ν) (hr : 0 < r) (hrs : r ≤ s) :
    growth ν s ≤ growth ν r := by
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_left hν.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrs 3) (by norm_num))

theorem right_outer_bound {ν r : ℝ} (hν : 0 < ν)
    (hr : r ∈ Icc (1 / 2 : ℝ) 1) :
    rightSolution ν r ≤ growth ν (1 / 2) * weight ν 1 * (1 - r) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hp : normalization ν - primitive ν r ≤ (1-r) * weight ν 1 := by
    rw [primitive_complement]
    have hi := intervalIntegral.integral_mono_on hr.2
      ((weight_continuous ν).intervalIntegrable r 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => weight ν 1) volume r 1)
      (fun s hs => weight_monotone_on hν (hr0.le.trans hs.1) (show (0 : ℝ) ≤ 1 by norm_num) hs.2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hi
  have hn : 0 ≤ normalization ν - primitive ν r := by
    rw [primitive_complement]
    exact intervalIntegral.integral_nonneg_of_forall hr.2 (weight_nonnegative ν)
  calc
    rightSolution ν r = growth ν r * (normalization ν - primitive ν r) := rfl
    _ ≤ growth ν (1 / 2) * ((1-r)*weight ν 1) :=
      mul_le_mul (growth_antitone hν (by norm_num) hr.1) hp hn (exp_pos _).le
    _ = _ := by ring

theorem green_outer_bound {ν r s : ℝ} (hν : 0 < ν)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    green ν r s ≤ outerConstant ν * (1-r) := by
  have hC : 0 ≤ outerConstant ν := (by norm_num : (0 : ℝ) ≤ 2).trans
    (outerConstant_two_le ν)
  by_cases hrh : r ≤ 1 / 2
  · have hG : green ν r s ≤ 1 :=
      ((green_bounds hν hr hs).2.trans (min_le_left _ _)).trans hr.2
    have h₂ : 1 ≤ 2 * (1-r) := by linarith
    exact hG.trans (h₂.trans (mul_le_mul_of_nonneg_right
      (outerConstant_two_le ν) (sub_nonneg.mpr hr.2)))
  · let l := min r s
    let u := max r s
    have hu : u ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨(le_of_not_ge hrh).trans (le_max_left _ _), max_le hr.2 hs.2⟩
    have hl : 0 < l := lt_min hr.1 hs.1
    have hL : leftSolution ν l ≤ 1 :=
      (left_bounds hν hl.le).2.trans ((min_le_left _ _).trans hr.2)
    have hR : 0 ≤ rightSolution ν u :=
      (right_bounds hν ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩).1
    have hZ := normalization_positive hν
    calc
      green ν r s = leftSolution ν l * rightSolution ν u / normalization ν := rfl
      _ ≤ rightSolution ν u / normalization ν :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_left hR hL) hZ.le
      _ ≤ (growth ν (1 / 2) * weight ν 1 * (1-u)) / normalization ν :=
        div_le_div_of_nonneg_right (right_outer_bound hν hu) hZ.le
      _ = (growth ν (1 / 2) * weight ν 1 / normalization ν) * (1-u) := by ring
      _ ≤ outerConstant ν * (1-u) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hu.2)
      _ ≤ outerConstant ν * (1-r) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left r s) 1) hC

theorem kernel_tip_bound {ν r : ℝ} (hν : 0 < ν) (hr : r ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : ‖kernel ν r s‖ ≤ r := by
  rw [Real.norm_of_nonneg (kernel_nonnegative hν r s)]
  unfold kernel
  split_ifs with h
  · exact (green_bounds hν h.1 h.2).2.trans (min_le_left _ _)
  · exact hr.1

theorem kernel_outer_bound {ν r : ℝ} (hν : 0 < ν) (hr : r ∈ Icc (0 : ℝ) 1)
    (s : ℝ) : ‖kernel ν r s‖ ≤ outerConstant ν * (1-r) := by
  rw [Real.norm_of_nonneg (kernel_nonnegative hν r s)]
  unfold kernel
  split_ifs with h
  · exact green_outer_bound hν h.1 h.2
  · exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (outerConstant_two_le ν))
      (sub_nonneg.mpr hr.2)

theorem greenResponse_endpoint_bounds {ν : ℝ} (hν : 0 < ν)
    (f : RealRadialL2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |greenResponse ν f r| ≤ (∫ s, ‖f s‖ ∂radialMeasure) * r ∧
      |greenResponse ν f r| ≤
        (outerConstant ν * (∫ s, ‖f s‖ ∂radialMeasure)) * (1-r) := by
  have hi := ((Lp.memLp f).integrable (by norm_num)).norm
  constructor
  · have h := norm_integral_le_of_norm_le (hi.const_mul r)
      (Eventually.of_forall fun s =>
        (norm_mul (kernel ν r s) (f s)).trans_le
          (mul_le_mul_of_nonneg_right (kernel_tip_bound hν hr s) (norm_nonneg _)))
    simpa only [greenResponse, Real.norm_eq_abs, integral_mul_const, mul_comm r] using h
  · have h := norm_integral_le_of_norm_le (hi.const_mul (outerConstant ν*(1-r)))
      (Eventually.of_forall fun s =>
        (norm_mul (kernel ν r s) (f s)).trans_le
          (mul_le_mul_of_nonneg_right (kernel_outer_bound hν hr s) (norm_nonneg _)))
    rw [integral_const_mul] at h
    simpa only [greenResponse, Real.norm_eq_abs, mul_right_comm (outerConstant ν)] using h

/-- The classical representative and both linear endpoint bounds are
derived from the actual Green eigenvector, before the form core is
identified. -/
theorem greenOperator_mode_endpoint_data {ν e : ℝ} (hν : 0 < ν) (he : e ≠ 0)
    (f : RealRadialL2) (hef : greenOperator hν f = e • f) :
    ∃ u g : ℝ → ℝ, ∃ M : ℝ, Continuous u ∧ ClassicalMode ν e⁻¹ u g ∧
      (∀ᵐ r ∂radialMeasure, f r = u r) ∧ 0 ≤ M ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, |u r| ≤ M*(1-r)) := by
  obtain ⟨u, g, hC, h₀, h₁, hfu, hu, hg⟩ := greenOperator_classical_mode hν he f hef
  let I := ∫ s, ‖f s‖ ∂radialMeasure
  let M := outerConstant ν * I / |e|
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hC1 : 1 ≤ outerConstant ν := (by norm_num : (1 : ℝ) ≤ 2).trans
    (outerConstant_two_le ν)
  have hIB : I ≤ outerConstant ν * I := le_mul_of_one_le_left hI hC1
  have heq : u =ᵐ[radialMeasure] (fun r => greenResponse ν f r/e) := by
    filter_upwards [greenOperator_coe hν f, Lp.coeFn_smul e f, hfu] with r hr hs hfr
    rw [hef, hs, Pi.smul_apply, smul_eq_mul, hfr] at hr
    exact (eq_div_iff he).mpr ((mul_comm _ _).trans hr)
  have hp := Measure.eqOn_of_ae_eq heq hC.continuousOn
    ((greenResponse_continuous hν f).div_const e).continuousOn
    (Ioc_subset_closure_interior (0 : ℝ) 1)
  refine ⟨u, g, M, hC, ⟨hC.continuousOn, h₀, h₁, hu, hg⟩, hfu,
    div_nonneg (mul_nonneg (zero_le_one.trans hC1) hI) (abs_nonneg e), ?_, ?_⟩
  · intro r hr
    have hb := (greenResponse_endpoint_bounds hν f ⟨hr.1.le, hr.2.le⟩).1
    rw [hp ⟨hr.1, hr.2.le⟩, abs_div]
    calc
      _ ≤ (I*r)/|e| := div_le_div_of_nonneg_right hb (abs_nonneg e)
      _ ≤ (outerConstant ν*I*r)/|e| := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hIB hr.1.le) (abs_nonneg e)
      _ = M*r := by dsimp only [M]; ring
  · intro r hr
    have hb := (greenResponse_endpoint_bounds hν f ⟨hr.1.le, hr.2.le⟩).2
    rw [hp ⟨hr.1, hr.2.le⟩, abs_div]
    calc
      _ ≤ (outerConstant ν*I*(1-r))/|e| :=
        div_le_div_of_nonneg_right hb (abs_nonneg e)
      _ = M*(1-r) := by dsimp only [M]; ring

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin endpoint audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.outerConstant_two_le,
    `UV.NormalSpin.growth_antitone,
    `UV.NormalSpin.right_outer_bound,
    `UV.NormalSpin.green_outer_bound,
    `UV.NormalSpin.kernel_tip_bound,
    `UV.NormalSpin.kernel_outer_bound,
    `UV.NormalSpin.greenResponse_endpoint_bounds,
    `UV.NormalSpin.greenOperator_mode_endpoint_data]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin endpoint root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin endpoint axiom {dependency}"
  Lean.logInfo m!"Normal spin endpoint roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin endpoint namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin endpoint transitive axioms: {state.axioms.toList}"
