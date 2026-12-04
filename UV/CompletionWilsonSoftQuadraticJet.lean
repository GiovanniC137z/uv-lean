import UV.CompletionWilsonSoftBulkPairing
import UV.WilsonChargeVacuumOrders
import Lean.Util.CollectAxioms

/-! The actual second electric jet before Gaussian contraction.

This is a chain-rule calculation on the existing nonlinear measured
Wilson source. The two terms use the actual linear and contact marks
and the first and second derivatives of the same restored determinant.
The ordinary carrier limit is the actual infinite-source electric
derivative. The full displaced first trace remains in both source
marks. No replacement of the original determinant by a quadratic
polynomial is made.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

theorem soft_second_curve_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (F : ℕ → ℝ → E) (hF : ∀ n t, HasDerivAt (F n) (F (n + 1) t) t) (t : ℝ) :
    iteratedDeriv 2 (G ∘ F 0) t =
      (fderiv ℝ (fderiv ℝ G) (F 0 t) (F 1 t)) (F 1 t) +
        fderiv ℝ G (F 0 t) (F 2 t) := by
  have dG : Differentiable ℝ G := hG.differentiable (by decide)
  have dDG : Differentiable ℝ (fderiv ℝ G) :=
    ((contDiff_infty.mp hG 2).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have first (s : ℝ) : deriv (G ∘ F 0) s = fderiv ℝ G (F 0 s) (F 1 s) :=
    ((dG (F 0 s)).hasFDerivAt.comp_hasDerivAt s (hF 0 s)).deriv
  have second := (((dDG (F 0 t)).hasFDerivAt.comp_hasDerivAt t (hF 0 t)).clm_apply (hF 1 t)).deriv
  have hfirst : deriv (G ∘ F 0) = fun s => fderiv ℝ G (F 0 s) (F 1 s) := funext first
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hfirst]
  exact second

theorem soft_charge_mark_at_zero (n : ℕ) (x : ℝ) :
    phaseMark n 0 x = (-Complex.I * (x : ℂ)) ^ n := by
  change (-Complex.I * (x : ℂ)) ^ n *
    Complex.exp ((0 : ℂ) * (-Complex.I * (x : ℂ))) = _
  simp only [zero_mul, Complex.exp_zero, mul_one]

theorem soft_physical_trace_mark_zero (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus) (n : ℕ) :
    (physicalSource m w g h mx mom n 0).1 =
      (g : ℂ) * wilsonFirstWeight m w h (fun j b x => (-Complex.I * (X j b x : ℂ)) ^ n) := by
  simp only [physicalSource, chargeTraceMark, soft_charge_mark_at_zero]

theorem soft_physical_kernel_mark_zero (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (n : ℕ) (i k : Slot) :
    matrixEntry (physicalSource m w g h mx mom n 0).2 i k =
      (g : ℂ) * sampleSection id m w h
        (fun j b x => (-Complex.I * (X j b x : ℂ)) ^ n) i k := by
  change (g : ℂ) * matrixEntry
    (physicalMarkHS m w h (fun j b => phaseLp (mx j b) (mom j b) n 0)) i k = _
  rw [full_mark_entry]
  change (g : ℂ) * sectionMark id m w h mx mom n 0 i k = _
  rw [← sample_section_at_order id m w h mx mom n 0]
  simp only [soft_charge_mark_at_zero]

/-- The point at which both determinant derivatives are evaluated is
the same actual zero-photon source for every measured interval field. -/
theorem soft_physical_zero_source_independent (m w g : ℝ) (h : Fin 4 → ℝ)
    {X Y : Fin 4 → Bool → Torus → ℝ}
    (mx : ∀ j b, Measurable (X j b))
    (momX : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (my : ∀ j b, Measurable (Y j b))
    (momY : ∀ j b (n : ℕ), MemLp (fun x => |Y j b x| ^ n) 2 Mtorus) :
    physicalSource m w g h mx momX 0 0 = physicalSource m w g h my momY 0 0 := by
  apply Prod.ext
  · simp only [soft_physical_trace_mark_zero, pow_zero]
  · ext i
    change matrixEntry (physicalSource m w g h mx momX 0 0).2 i.1 i.2 =
      matrixEntry (physicalSource m w g h my momY 0 0).2 i.1 i.2
    simp only [soft_physical_kernel_mark_zero, pow_zero]

def softFiniteElectricSecond (s : Finset Slot) (a₀ a₁ a₂ : TraceKernel Slot) : ℂ :=
  (fderiv ℝ (fderiv ℝ (restoredCut s)) a₀ a₁) a₁ +
    fderiv ℝ (restoredCut s) a₀ a₂

/-- The literal nonlinear measured finite Wilson determinant has the
displayed second electric derivative. The contact mark is linear in
the source's second phase mark; the two first marks are contracted by
the second derivative of that same restored determinant. -/
theorem soft_physical_finite_second_jet (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
    (s : Finset TorusMode) :
    iteratedDeriv 2
      (fun e => sampleWeight s m w g h (fun j b x => phaseMark 0 e (X j b x))) 0 =
      softFiniteElectricSecond (spinBox s)
        (physicalSource m w g h mx mom 0 0)
        (physicalSource m w g h mx mom 1 0)
        (physicalSource m w g h mx mom 2 0) := by
  rw [sample_curve_cut m w g h mx mom s]
  exact soft_second_curve_chain (restoredCut (spinBox s)) ((cut_regular (spinBox s)).restrict_scalars ℝ)
    (physicalSource m w g h mx mom)
    (fun n t => (trace_derivative m w g h mx mom n t).prodMk
      (charge_kernel_derivative m w g h mx mom n t)) 0

/-- The computed finite quadratic marks converge to the actual
cutoff-free Wilson electric derivative, with the original nonlinear
weight on the right-hand side. -/
theorem soft_physical_second_jet_limit (m w g : ℝ) (h : Fin 4 → ℝ)
    {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
    (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus) :
    Tendsto (fun s : Finset TorusMode => softFiniteElectricSecond (spinBox s)
      (physicalSource m w g h mx mom 0 0)
      (physicalSource m w g h mx mom 1 0)
      (physicalSource m w g h mx mom 2 0)) atTop
      (𝓝 (iteratedDeriv 2 (chargeWeight m w g h mx mom) 0)) := by
  simpa only [soft_physical_finite_second_jet m w g h mx mom] using
    (all_sample_charge_orders m w g h mx mom).2 2 0

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson actual quadratic-jet audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_second_curve_chain,
    `UV.WilsonSoft.soft_charge_mark_at_zero,
    `UV.WilsonSoft.soft_physical_trace_mark_zero,
    `UV.WilsonSoft.soft_physical_kernel_mark_zero,
    `UV.WilsonSoft.soft_physical_zero_source_independent,
    `UV.WilsonSoft.soft_physical_finite_second_jet,
    `UV.WilsonSoft.soft_physical_second_jet_limit]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson actual quadratic-jet root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson actual quadratic-jet axiom {dependency}"
  Lean.logInfo m!"Wilson actual quadratic-jet roots passed: {roots.size}"
  Lean.logInfo m!"Wilson actual quadratic-jet namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson actual quadratic-jet transitive axioms: {state.axioms.toList}"
