import UV.CompletionWilsonSoftRadiusCutAverage
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact real-quadrature polarization of the two complex sources.

The two Hermitian amplitude vectors are (1/2,1/2) and
(-i/2,i/2). Their second directional derivatives add to the mixed
complex derivative. This identity is proved for the actual finite
holomorphic source and passed to its constructed full-source limit.
It records the factor associated with a sum of the two real
quadratures, rather than silently assigning that sum to one of them.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_complex_line_second {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ 2 F) (a : ℂ × ℂ) :
    iteratedDeriv 2 (fun e : ℝ => F (e • a)) 0 =
      fderiv ℂ (fderiv ℂ F) (0, 0) a a := by
  have dF := hF.differentiable (by norm_num)
  have dDF := (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
    (by norm_num)
  have line (z : ℂ) : HasDerivAt (fun u : ℂ => u • a) a z := by
    simpa only [one_smul] using (hasDerivAt_id z).smul_const a
  have first (z : ℂ) : deriv (fun u : ℂ => F (u • a)) z = fderiv ℂ F (z • a) a :=
    ((dF (z • a)).hasFDerivAt.comp_hasDerivAt z (line z)).deriv
  have second := (((dDF ((0 : ℂ) • a)).hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => z • a) 0 (line 0)).clm_apply
    (hasDerivAt_const (0 : ℂ) a)).deriv
  have complex : iteratedDeriv 2 (fun u : ℂ => F (u • a)) 0 =
      fderiv ℂ (fderiv ℂ F) (0, 0) a a := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [funext first]
    simpa only [zero_smul, map_zero, add_zero, Function.comp_apply] using second
  have holo : Differentiable ℂ (fun u : ℂ => F (u • a)) :=
    fun z => (dF (z • a)).comp z (line z).differentiableAt
  have real := congrFun (real_slice_derivs holo 2) 0
  have curves : (fun e : ℝ => F ((e : ℂ) • a)) = fun e : ℝ => F (e • a) := by
    funext e
    apply congrArg F
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul]
  rw [curves, Complex.ofReal_zero] at real
  exact real.trans complex

theorem soft_complex_mixed_second {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ 2 F) :
    deriv (fun x : ℂ => deriv (fun y : ℂ => F (x, y)) 0) 0 =
      fderiv ℂ (fderiv ℂ F) (0, 0) (1, 0) (0, 1) := by
  have dF := hF.differentiable (by norm_num)
  have dDF := (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
    (by norm_num)
  have first (x : ℂ) : deriv (fun y : ℂ => F (x, y)) 0 = fderiv ℂ F (x, 0) (0, 1) :=
    ((dF (x, 0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℂ) x).prodMk (hasDerivAt_id (0 : ℂ)))).deriv
  have second := (((dDF (0, 0)).hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => (z, (0 : ℂ))) 0
    ((hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ)))).clm_apply
      (hasDerivAt_const (0 : ℂ) ((0, 1) : ℂ × ℂ))).deriv
  simpa only [first, map_zero, add_zero] using second

theorem soft_quadrature_bilinear_polarization
    (B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) →L[ℂ] ℂ)
    (symmetric : ∀ x y, B x y = B y x) :
    B (softQuadratureAmplitudes 1) (softQuadratureAmplitudes 1) +
      B (softQuadratureAmplitudes Complex.I) (softQuadratureAmplitudes Complex.I) =
        B (1, 0) (0, 1) := by
  let e₁ : ℂ × ℂ := (1, 0)
  let e₂ : ℂ × ℂ := (0, 1)
  have cosine : softQuadratureAmplitudes 1 = ((1 / 2 : ℂ) • e₁) + ((1 / 2 : ℂ) • e₂) := by
    ext <;> norm_num [softQuadratureAmplitudes, e₁, e₂]
  have sine : softQuadratureAmplitudes Complex.I =
      ((-Complex.I / 2 : ℂ) • e₁) + ((Complex.I / 2 : ℂ) • e₂) := by
    ext <;> simp [softQuadratureAmplitudes, e₁, e₂]
  rw [cosine, sine]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [symmetric e₂ e₁]
  change _ = B e₁ e₂
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The second derivatives of the cosine and sine sources add to
one mixed amplitude derivative, with the Hermitian one-half
coefficients already included in their definitions. -/
theorem soft_holomorphic_quadrature_polarization {F : ℂ × ℂ → ℂ} (hF : ContDiff ℂ 2 F) :
    iteratedDeriv 2 (fun e : ℝ => F (e • softQuadratureAmplitudes 1)) 0 +
      iteratedDeriv 2 (fun e : ℝ => F (e • softQuadratureAmplitudes Complex.I)) 0 =
        deriv (fun x : ℂ => deriv (fun y : ℂ => F (x, y)) 0) 0 := by
  rw [soft_complex_line_second hF, soft_complex_line_second hF, soft_complex_mixed_second hF]
  exact soft_quadrature_bilinear_polarization _
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq

theorem soft_radius_finite_quadrature_polarization {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (p : TorusMode)
    (s : Finset FourierSpinSlot) :
    iteratedDeriv 2 (fun e : ℝ => softNonlinearCutWeight hR M w 1 h probe p s
        (e • softQuadratureAmplitudes 1)) 0 +
      iteratedDeriv 2 (fun e : ℝ => softNonlinearCutWeight hR M w 1 h probe p s
        (e • softQuadratureAmplitudes Complex.I)) 0 =
      deriv (fun x : ℂ => deriv (fun y : ℂ => softNonlinearCutWeight hR M w 1 h probe p s (x, y)) 0) 0 :=
  soft_holomorphic_quadrature_polarization
    (contDiff_infty.mp (soft_nonlinear_cut_weight_contDiff hR M w 1 h probe p s) 2)

theorem soft_radius_quadrature_charge_sections {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (p : TorusMode) (a : ℂ)
    (n : ℕ) (e : ℝ) :
    Tendsto (fun s : Finset TorusMode => iteratedDeriv n
      (fun v : ℝ => softNonlinearCutWeight hR M w 1 h probe p (spinBox s)
        (v • softQuadratureAmplitudes a)) e) atTop
      (𝓝 (iteratedDeriv n (fun v : ℝ => softNonlinearWeight hR M w 1 h probe p
        (v • softQuadratureAmplitudes a)) e)) := by
  let mx := fun j b => (soft_quadrature_profile_continuous h p probe a j b).measurable
  let mom := soft_quadrature_profile_moments h p probe a
  have finite (s : Finset TorusMode) :
      (fun v => softRadiusSampleWeight s R M w h
        (fun j b x => phaseMark 0 v (softQuadratureProfile h p probe a j b x))) =
        (fun v : ℝ => softNonlinearCutWeight hR M w 1 h probe p (spinBox s)
          (v • softQuadratureAmplitudes a)) := by
    rw [soft_radius_sample_curve_cut hR M w h mx mom s]
    funext v
    rw [Function.comp_apply, show softRadiusMeasuredSource hR M w h mx mom 0 v = _ from
      soft_radius_quadrature_source hR M w h p probe a v]
    rfl
  have full : softRadiusMeasuredWeight hR M w h mx mom =
      fun v : ℝ => softNonlinearWeight hR M w 1 h probe p (v • softQuadratureAmplitudes a) :=
    funext fun v => soft_radius_quadrature_weight hR M w h p probe a v
  have result := (soft_radius_sample_charge_orders hR M w h mx mom).2 n e
  simpa only [finite, full] using result

theorem soft_radius_full_quadrature_polarization {R : ℝ} (hR : 1 ≤ R)
    (M w : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (p : TorusMode) :
    iteratedDeriv 2 (fun e : ℝ => softNonlinearWeight hR M w 1 h probe p
        (e • softQuadratureAmplitudes 1)) 0 +
      iteratedDeriv 2 (fun e : ℝ => softNonlinearWeight hR M w 1 h probe p
        (e • softQuadratureAmplitudes Complex.I)) 0 =
      deriv (fun x : ℂ => deriv (fun y : ℂ => softNonlinearWeight hR M w 1 h probe p (x, y)) 0) 0 := by
  have left := (soft_radius_quadrature_charge_sections hR M w h probe p 1 2 0).add
    (soft_radius_quadrature_charge_sections hR M w h probe p Complex.I 2 0)
  have right := soft_nonlinear_mixed_mode_sections hR M w 1 h probe p 0 0
  apply tendsto_nhds_unique left
  exact right.congr (fun s => (soft_radius_finite_quadrature_polarization hR M w h probe p (spinBox s)).symm)

end UV.WilsonSoft
