import UV.CompletionWilsonSoftMeasuredRadius
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Exact deterministic quadratures of the measured physical source.

The real interval profile produced by boundary amputation is inserted
into the same measured source. Its full nonlinear exponential equals
the earlier polarized two-source exponential, including the factor
one half in each Hermitian Fourier component. This is an equality of
the complete source and its restored determinant, before taking any
Taylor coefficient or Gaussian expectation.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

def softQuadratureAmplitudes (c : ℂ) : ℂ × ℂ := (conj c / 2, c / 2)

theorem soft_quadrature_complex (p : TorusMode) (c : ℂ) (x : Torus) :
    (((conj c * torusCharacter p x).re : ℝ) : ℂ) =
      (softQuadratureAmplitudes c).1 * torusCharacter p x +
        (softQuadratureAmplitudes c).2 * torusCharacter (-p) x := by
  rw [UV.ContinueCurvatureModes.torusCharacter_neg]
  apply Complex.ext <;>
    simp [softQuadratureAmplitudes, Complex.mul_re, Complex.mul_im] <;> ring

def softQuadratureProfile (h : Fin 4 → ℝ) (p : TorusMode) (probe : Fin 4) (c : ℂ)
    (j : Fin 4) (b : Bool) (x : Torus) : ℝ :=
  if j = probe then portSign b * h j * (conj c * torusCharacter p x).re else 0

theorem soft_quadrature_profile_continuous (h : Fin 4 → ℝ) (p : TorusMode)
    (probe : Fin 4) (c : ℂ) (j : Fin 4) (b : Bool) :
    Continuous (softQuadratureProfile h p probe c j b) := by
  unfold softQuadratureProfile
  by_cases hj : j = probe
  · simp only [if_pos hj]
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (torusCharacter p).continuous))
  · simp only [if_neg hj]
    exact continuous_const

theorem soft_quadrature_profile_moments (h : Fin 4 → ℝ) (p : TorusMode)
    (probe : Fin 4) (c : ℂ) (j : Fin 4) (b : Bool) (n : ℕ) :
    MemLp (fun x => |softQuadratureProfile h p probe c j b x| ^ n) 2 Mtorus :=
  ((soft_quadrature_profile_continuous h p probe c j b).abs.pow n).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem soft_quadrature_profile_interval (g : WilsonGeometry) (p : TorusMode)
    (probe : Fin 4) (c : ℂ) (u : IntervalPort) :
    softQuadratureProfile (fun j => (g.2 j : ℝ)) p probe c u.1 u.2.1 u.2.2 =
      softTransverseIntervalQuadrature g p probe c u := by
  by_cases hu : u.1 = probe <;> simp [softQuadratureProfile, softTransverseIntervalQuadrature, hu]

/-- Electric charge scales the same pair of Hermitian amplitudes.
The equality concerns the complete phase, not just its first jets. -/
theorem soft_quadrature_phase (h : Fin 4 → ℝ) (p : TorusMode)
    (probe : Fin 4) (c : ℂ) (j : Fin 4) (b : Bool) (e : ℝ) (x : Torus) :
    phaseMark 0 e (softQuadratureProfile h p probe c j b x) =
      softLinkSource probe p 1 h j b (e • softQuadratureAmplitudes c) x := by
  simp only [phaseMark, pow_zero, one_mul]
  by_cases hj : j = probe
  · rw [softLinkSource, if_pos hj, soft_nonlinear_phase_apply]
    change Complex.exp ((e : ℂ) * (-Complex.I *
      ((softQuadratureProfile h p probe c j b x : ℝ) : ℂ))) = _
    apply congrArg Complex.exp
    simp only [softQuadratureProfile, if_pos hj, Complex.ofReal_mul,
      softPhaseGenerator, Complex.ofReal_one, mul_one,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    rw [soft_quadrature_complex]
    simp only [portSign]
    split_ifs <;> push_cast <;> ring
  · rw [softLinkSource, if_neg hj]
    change Complex.exp ((e : ℂ) * (-Complex.I *
      ((softQuadratureProfile h p probe c j b x : ℝ) : ℂ))) = 1
    simp only [softQuadratureProfile, if_neg hj, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]

theorem soft_quadrature_phase_lp (h : Fin 4 → ℝ) (p : TorusMode)
    (probe : Fin 4) (c : ℂ) (j : Fin 4) (b : Bool) (e : ℝ) :
    phaseLp (soft_quadrature_profile_continuous h p probe c j b).measurable
      (soft_quadrature_profile_moments h p probe c j b) 0 e =
      ContinuousMap.toLp 2 Mtorus ℂ
        (softLinkSource probe p 1 h j b (e • softQuadratureAmplitudes c)) := by
  apply Lp.ext
  filter_upwards [show
    (⇑(phaseLp (soft_quadrature_profile_continuous h p probe c j b).measurable
      (soft_quadrature_profile_moments h p probe c j b) 0 e) : Torus → ℂ) =ᵐ[Mtorus]
        (fun x => phaseMark 0 e (softQuadratureProfile h p probe c j b x))
      from MemLp.coeFn_toLp _,
    (softLinkSource probe p 1 h j b (e • softQuadratureAmplitudes c)).coeFn_toLp
      (p := 2) (𝕜 := ℂ) Mtorus] with x hx hy
  rw [hx, hy, soft_quadrature_phase]

theorem soft_radius_two_source_trace (R M w e : ℝ) (h : Fin 4 → ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) :
    softRadiusFirstWeight R M w h (fun j b x => softLinkSource probe q e h j b z x) =
      softRestoredFirstTrace R M w e h probe q z := by
  classical
  let c := fun j : Fin 4 =>
    ((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R (h j) / M : ℝ) : ℂ)
  let u := softPhaseMean (softNonlinearPhase q (softPhaseGenerator 1 e (h probe)) z) +
    softPhaseMean (softNonlinearPhase q (softPhaseGenerator (-1) e (h probe)) z) - 2
  have term (j : Fin 4) :
      c j * (softPhaseMean (softLinkSource probe q e h j true z) +
        softPhaseMean (softLinkSource probe q e h j false z)) =
      2 * c j + if j = probe then c probe * u else 0 := by
    by_cases hj : j = probe
    · subst j
      simp only [softLinkSource, if_true, Bool.false_eq_true, if_false, u]
      ring
    · simp only [softLinkSource, if_neg hj, soft_phase_mean_one, add_zero]
      ring
  have single : (∑ j : Fin 4, if j = probe then c probe * u else 0) = c probe * u := by simp
  have base : (∑ j : Fin 4, 2 * c j) =
      (((-4 * w * (2 * Real.pi * R) ^ 4 / M) *
        ∑ j : Fin 4, boxKernel R (h j) : ℝ) : ℂ) := by
    dsimp only [c]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold softRadiusFirstWeight
  simp_rw [← soft_phase_mean_integral]
  change (∑ j, c j * (softPhaseMean (softLinkSource probe q e h j true z) +
      softPhaseMean (softLinkSource probe q e h j false z))) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, single, base]
  rfl

def softRadiusQuadratureSource {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) (h : Fin 4 → ℝ)
    (p : TorusMode) (probe : Fin 4) (c : ℂ) (n : ℕ) (e : ℝ) : TraceKernel FourierSpinSlot :=
  softRadiusMeasuredSource hR M w h
    (fun j b => (soft_quadrature_profile_continuous h p probe c j b).measurable)
    (soft_quadrature_profile_moments h p probe c) n e

/-- The same source under the amputated deterministic interval profile
is exactly the polarized nonlinear source already used in the Hessian. -/
theorem soft_radius_quadrature_source {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    (h : Fin 4 → ℝ) (p : TorusMode) (probe : Fin 4) (c : ℂ) (e : ℝ) :
    softRadiusQuadratureSource hR M w h p probe c 0 e =
      softRestoredSource hR M w 1 h probe p (e • softQuadratureAmplitudes c) := by
  apply Prod.ext
  · change softRadiusFirstWeight R M w h
      (fun j b x => phaseMark 0 e (softQuadratureProfile h p probe c j b x)) = _
    simp only [soft_quadrature_phase]
    exact soft_radius_two_source_trace R M w 1 h probe p (e • softQuadratureAmplitudes c)
  · simp only [softRadiusQuadratureSource, softRadiusMeasuredSource, softRadiusMarkHS,
      soft_quadrature_phase_lp, softRestoredSource, softNonlinearHS]

theorem soft_radius_quadrature_weight {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    (h : Fin 4 → ℝ) (p : TorusMode) (probe : Fin 4) (c : ℂ) (e : ℝ) :
    restoredHS (softRadiusQuadratureSource hR M w h p probe c 0 e) =
      softNonlinearWeight hR M w 1 h probe p (e • softQuadratureAmplitudes c) := by
  rw [soft_radius_quadrature_source]
  rfl

end UV.WilsonSoft
