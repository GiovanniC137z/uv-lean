import UV.CompletionNormalSpinGreenODE
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! Continuous Dirichlet responses and classical eigenfunctions for
the actual spin Green integral operator. All endpoint statements are
proved for its concrete kernel, including the singular tip.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology

namespace UV.NormalSpin

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

theorem kernel_continuous {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    Continuous (fun r => kernel ν r s) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · let q := fun x : ℝ => max 0 (min x 1)
    have hq : Continuous q := continuous_const.max (continuous_id.min continuous_const)
    have hqS (x : ℝ) : q x ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hmin : Continuous (fun x => leftSolution ν (min (q x) s)) := by
      apply (left_continuousOn (h := 1) hν).comp_continuous (hq.min continuous_const)
      exact fun x => ⟨le_min (hqS x).1 hs.1.le, (min_le_left _ _).trans (hqS x).2⟩
    have hmax : Continuous (fun x => rightSolution ν (max (q x) s)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ContinuousAt.comp (g := rightSolution ν) (f := fun y => max (q y) s)
        (right_derivative ν (hs.1.trans_le (le_max_right (q x) s))).continuousAt
        (hq.max continuous_const).continuousAt
    have h := (hmin.mul hmax).div_const (normalization ν)
    convert h using 1
    ext x
    by_cases h₀ : 0 < x
    · by_cases h₁ : x ≤ 1
      · simp [kernel, hs, h₀, h₁, green, q, max_eq_right h₀.le]
      · have hq₁ : q x = 1 := by simp [q, min_eq_right (le_of_not_ge h₁)]
        have hd := (green_dirichlet_values ν s ⟨hs.1.le, hs.2⟩).2
        simpa [kernel, hs, h₁, hq₁, green] using hd.symm
    · have hq₀ : q x = 0 := max_eq_left ((min_le_left _ _).trans (le_of_not_gt h₀))
      have hd := (green_dirichlet_values ν s ⟨hs.1.le, hs.2⟩).1
      simpa [kernel, hs, h₀, hq₀, green] using hd.symm
  · simpa [kernel, hs] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

def greenResponse (ν : ℝ) (f : RealRadialL2) (r : ℝ) : ℝ :=
  ∫ s, kernel ν r s * f s ∂radialMeasure

theorem greenResponse_continuous {ν : ℝ} (hν : 0 < ν) (f : RealRadialL2) :
    Continuous (greenResponse ν f) := by
  apply continuous_of_dominated (bound := fun s => ‖f s‖)
  · intro r
    exact (((kernel_measurable ν).comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · intro r
    filter_upwards with s
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (kernel_bound hν r s) (norm_nonneg (f s))
  · exact ((Lp.memLp f).integrable (by norm_num)).norm
  · exact Eventually.of_forall fun s => (kernel_continuous hν s).mul continuous_const

theorem greenResponse_dirichlet (ν : ℝ) (f : RealRadialL2) :
    greenResponse ν f 0 = 0 ∧ greenResponse ν f 1 = 0 := by
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards with s
    rw [(kernel_boundary ν s).1, zero_mul]
    rfl
  · apply integral_eq_zero_of_ae
    filter_upwards with s
    rw [(kernel_boundary ν s).2, zero_mul]
    rfl

theorem greenResponse_at_continuous {ν : ℝ} (hν : 0 < ν)
    (f : RealRadialL2) (u : ℝ → ℝ) (hC : Continuous u)
    (hf : ∀ᵐ s ∂radialMeasure, f s = u s) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    greenResponse ν f r = greenApplied ν u r := by
  rw [greenApplied_eq_integral hν u hC hr, intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [hf, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hsu hs
  simp [kernel, hs, hr.1, hr.2.le, hsu]

theorem greenOperator_classical_mode {ν e : ℝ} (hν : 0 < ν) (he : e ≠ 0)
    (f : RealRadialL2) (hef : greenOperator hν f = e • f) :
    ∃ u g : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ᵐ r ∂radialMeasure, f r = u r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (g r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((potential ν r-e⁻¹)*u r) r) := by
  let u := fun r => greenResponse ν f r / e
  let g := fun r => greenGradient ν u r / e
  have hC : Continuous u := (greenResponse_continuous hν f).div_const e
  have hf : ∀ᵐ r ∂radialMeasure, f r = u r := by
    filter_upwards [greenOperator_coe hν f, Lp.coeFn_smul e f] with r hr hs
    rw [hef, hs, Pi.smul_apply, smul_eq_mul] at hr
    exact (eq_div_iff he).mpr ((mul_comm _ _).trans hr)
  have H (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      greenResponse ν f r = greenApplied ν u r :=
    greenResponse_at_continuous hν f u hC hf hr
  obtain ⟨h₀, h₁⟩ := greenResponse_dirichlet ν f
  refine ⟨u, g, hC, by simp [u, h₀], by simp [u, h₁], hf, ?_, ?_⟩
  · intro r hr
    have h := (green_solves hν u hC hr).1.div_const e
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact congrArg (fun z : ℝ => z/e) (H x hx)
  · intro r hr
    have h := (green_solves hν u hC hr).2.div_const e
    convert h using 1
    rw [← H r hr]
    dsimp only [u]
    field_simp

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin smoothing audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.kernel_continuous,
    `UV.NormalSpin.greenResponse_continuous,
    `UV.NormalSpin.greenResponse_dirichlet,
    `UV.NormalSpin.greenResponse_at_continuous,
    `UV.NormalSpin.greenOperator_classical_mode]
  for name in roots do
    unless env.contains name do throwError "Missing normal spin smoothing root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved normal spin smoothing axiom {dependency}"
  Lean.logInfo m!"Normal spin smoothing roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin smoothing namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin smoothing transitive axioms: {state.axioms.toList}"
