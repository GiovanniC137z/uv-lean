import UV.CompletionNormalSpinEnergy
import Mathlib.Analysis.Calculus.Deriv.Support
import Lean.Util.CollectAxioms

/-! Exact localization energy for the literal spin differential equation.
The proof first bootstraps the interior ODE to smoothness, so every
compact cutoff is an actual original test. The derivative of its compact
flux proves the energy identity without assuming that the uncut mode
belongs to the closed quadratic-form domain. -/

noncomputable section
open MeasureTheory Set Filter Real
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped Topology ContDiff
namespace UV.NormalSpin

structure ClassicalMode (ν E : ℝ) (u g : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  zero : u 0 = 0
  one : u 1 = 0
  first : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (g r) r
  second : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt g ((potential ν r-E)*u r) r

theorem mode_smooth {ν E : ℝ} {u g : ℝ → ℝ} (h : ClassicalMode ν E u g) :
    ContDiffOn ℝ ∞ u (Ioo 0 1) ∧ ContDiffOn ℝ ∞ g (Ioo 0 1) := by
  have hD (n : ℕ) : ContDiffOn ℝ n u (Ioo 0 1) ∧ ContDiffOn ℝ n g (Ioo 0 1) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr (h.cont.mono Ioo_subset_Icc_self),
        contDiffOn_zero.mpr fun x hx => (h.second x hx).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      have V : ContDiffOn ℝ n (potential ν) (Ioo 0 1) := by
        unfold potential
        exact (contDiffOn_const.div (contDiffOn_id.pow _) (fun r hr => pow_ne_zero _ hr.1.ne')).add
          (contDiffOn_const.div (contDiffOn_id.pow _) (fun r hr => pow_ne_zero _ hr.1.ne'))
      constructor
      · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun x hx => (h.first x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
        exact ih.2.congr (fun x hx => (h.first x hx).deriv)
      · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun x hx => (h.second x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
        exact ((V.sub contDiffOn_const).mul ih.1).congr (fun x hx => (h.second x hx).deriv)
  exact ⟨contDiffOn_infty.mpr fun n => (hD n).1,contDiffOn_infty.mpr fun n => (hD n).2⟩

private theorem cutoff_mul_smooth {χ u : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo 0 1)
    (hu : ContDiffOn ℝ ∞ u (Ioo 0 1)) : ContDiff ℝ ∞ (fun r => χ r*u r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · exact hc.contDiffAt.mul ((hu x hx).contDiffAt (isOpen_Ioo.mem_nhds hx))
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change χ y = 0 at hy
    simp [hy]

theorem localized_mode_test {ν E : ℝ} {u g χ : ℝ → ℝ} (h : ClassicalMode ν E u g)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo 0 1) :
    ContDiff ℝ ∞ (fun r => χ r*u r) ∧ tsupport (fun r => χ r*u r) ⊆ Ioo 0 1 := by
  exact ⟨cutoff_mul_smooth hc hs (mode_smooth h).1,(tsupport_mul_subset_left (f := χ) (g := u)).trans hs⟩

set_option maxHeartbeats 600000 in
theorem localized_mode_energy {ν E : ℝ} {u g χ : ℝ → ℝ} (h : ClassicalMode ν E u g)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo 0 1) :
    radialEnergy ν (fun r => χ r*u r) =
      E*(∫ r in Ioc (0:ℝ) 1,(χ r*u r)^2) + ∫ r in Ioc (0:ℝ) 1, (deriv χ r)^2*(u r)^2 := by
  let flux := fun r => χ r^2*u r*g r
  have hχ' := (contDiff_infty_iff_deriv.mp hc).2
  have hχ (r : ℝ) := (hc.differentiable (by simp) r).hasDerivAt
  have smooth := mode_smooth h
  have hflux : ContDiff ℝ ∞ flux := by
    have H := cutoff_mul_smooth hc hs (((hc.contDiffOn.mul smooth.1).mul smooth.2))
    convert H using 1
    funext r
    dsimp [flux]
    ring
  have smoothU := (localized_mode_test h hc hs).1
  have hts : tsupport (deriv χ) ⊆ Ioo 0 1 := (closure_minimal (support_deriv_subset (f := χ)) (isClosed_tsupport χ)).trans hs
  have hχ'u := cutoff_mul_smooth hχ' hts smooth.1
  have hflat (r : ℝ) (hx : r ∉ Ioo 0 1) : flux r = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
    simp [flux,hz]
  have hdflux := (contDiff_infty_iff_deriv.mp hflux).2.continuous
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => (hflux.differentiable (by simp) r).hasDerivAt) (hdflux.intervalIntegrable ..)
  simp only [intervalIntegral.integral_of_le zero_le_one,hflat 0 (by simp),hflat 1 (by simp),sub_zero] at hi
  have cost_cont : Continuous (fun r => (deriv χ r)^2*(u r)^2) := by
    simpa only [mul_pow] using hχ'u.continuous.pow 2
  have compact_int (f : ℝ → ℝ) (hc' : Continuous f) : IntegrableOn f (Ioc (0:ℝ) 1) :=
    hc'.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold radialEnergy
  calc
    _ = ∫ r in Ioc (0:ℝ) 1, deriv flux r + E*(χ r*u r)^2 + (deriv χ r)^2*(u r)^2 := by
      apply integral_congr_ae
      change _ =ᵐ[radialMeasure] _
      rw [radial_measure_eq_open]
      filter_upwards [ae_restrict_mem (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
      have hu := h.first r hr
      have hg := h.second r hr
      have D := ((((hχ r).pow 2).mul hu).mul hg).deriv
      change deriv flux r = _ at D
      have hu' := ((hχ r).mul hu).deriv
      change deriv (fun r => χ r*u r) r = _ at hu'
      rw [D,hu']
      simp only [Pi.mul_apply,Pi.pow_apply]
      ring
    _ = _ := by
      let mu : Measure ℝ := volume.restrict (Ioc 0 1)
      have iF : Integrable (deriv flux) mu := compact_int _ hdflux
      have iU : Integrable (fun r => (χ r*u r)^2) mu := compact_int _ (smoothU.continuous.pow 2)
      have iE : Integrable (fun r => E*(χ r*u r)^2) mu := iU.const_mul E
      have iC : Integrable (fun r => (deriv χ r)^2*(u r)^2) mu := compact_int _ cost_cont
      have iFE : Integrable (fun r => deriv flux r+E*(χ r*u r)^2) mu := iF.add iE
      change (∫ r, deriv flux r+E*(χ r*u r)^2 + (deriv χ r)^2*(u r)^2 ∂mu) =
        E * (∫ r, (χ r*u r)^2 ∂mu) + ∫ r, (deriv χ r)^2*(u r)^2 ∂mu
      rw [integral_add iFE iC,integral_add iF iE]
      change (∫ r, deriv flux r ∂mu) = 0 at hi
      rw [hi,zero_add,integral_const_mul]

end UV.NormalSpin

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Normal spin localization audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.NormalSpin.mode_smooth,
    `UV.NormalSpin.localized_mode_test,
    `UV.NormalSpin.localized_mode_energy]
  for name in roots do
    unless env.contains name do throwError "Missing Normal spin localization root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Normal spin localization axiom {dependency}"
  Lean.logInfo m!"Normal spin localization roots passed: {roots.size}"
  Lean.logInfo m!"Normal spin localization namespace audit passed: {names.length}"
  Lean.logInfo m!"Normal spin localization transitive axioms: {state.axioms.toList}"
