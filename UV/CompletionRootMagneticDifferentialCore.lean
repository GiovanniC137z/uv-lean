import UV.CompletionRootMagneticSpatialGraph
import UV.ContinueGaugeRootDifferential
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Literal differential identities needed for the spatial magnetic
operator. The Fourier derivative has the physical factor `i*k`, derived
from the proved `2*pi` normalization. The shifted oscillator coefficient
identity is derived from the existing actual fibre graph on compact tests.

These are identities for actual derivatives and actual Lebesgue integrals.
They do not assert that a selected set of spatial tests is a graph core;
the remaining density/closure identification is a separate obligation.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Set
open scoped FourierTransform InnerProductSpace ComplexConjugate
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform

namespace UV.RootMagneticDifferentialCore

section FourierDerivatives

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Differentiating an actual Schwartz input multiplies the physical
Fourier integral by `i` times its angular wave number. -/
theorem physicalFourier_pderiv (f : 𝓢(V, ℂ)) (a k : V) :
    physicalFourierIntegral (SchwartzMap.pderivCLM ℂ a f) k =
      Complex.I * (inner ℝ k a : ℂ) * physicalFourierIntegral f k := by
  have hf' : Integrable (fderiv ℝ (f : V → ℂ)) :=
    (SchwartzMap.fderivCLM ℂ f).integrable
  rw [physicalFourierIntegral_eq_cycles, physicalFourierIntegral_eq_cycles]
  change 𝓕 (fun x => fderiv ℝ (f : V → ℂ) x a) ((2 * Real.pi)⁻¹ • k) = _
  rw [← Real.fourierIntegral_continuousLinearMap_apply hf',
    Real.fourierIntegral_fderiv f.integrable f.differentiable hf']
  simp only [VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply,
    innerSL_apply, real_inner_smul_left, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem physicalFourier_pderiv_twice (f : 𝓢(V, ℂ)) (a k : V) :
    physicalFourierIntegral
      (SchwartzMap.pderivCLM ℂ a (SchwartzMap.pderivCLM ℂ a f)) k =
      -((inner ℝ k a : ℂ) ^ 2) * physicalFourierIntegral f k := by
  rw [physicalFourier_pderiv, physicalFourier_pderiv]
  calc
    _ = Complex.I ^ 2 * (inner ℝ k a : ℂ) ^ 2 * physicalFourierIntegral f k := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem physicalFourier_schwartz_add (f g : 𝓢(V, ℂ)) (k : V) :
    physicalFourierIntegral (f + g) k =
      physicalFourierIntegral f k + physicalFourierIntegral g k := by
  simp_rw [physicalFourierIntegral_eq_cycles]
  change (SchwartzMap.fourierTransformCLE ℂ (f + g)) _ =
    (SchwartzMap.fourierTransformCLE ℂ f) _ + (SchwartzMap.fourierTransformCLE ℂ g) _
  rw [map_add]
  rfl

theorem physicalFourier_schwartz_smul (c : ℂ) (f : 𝓢(V, ℂ)) (k : V) :
    physicalFourierIntegral (c • f) k = c * physicalFourierIntegral f k := by
  simp_rw [physicalFourierIntegral_eq_cycles]
  change (SchwartzMap.fourierTransformCLE ℂ (c • f)) _ =
    c * (SchwartzMap.fourierTransformCLE ℂ f) _
  rw [(SchwartzMap.fourierTransformCLE ℂ).map_smul]
  rfl

end FourierDerivatives

def transversePartial (j : Fin 3) : 𝓢(Transverse, ℂ) →L[ℂ] 𝓢(Transverse, ℂ) :=
  SchwartzMap.pderivCLM ℂ (EuclideanSpace.single j 1)

theorem physicalFourier_coordinate_derivative (f : 𝓢(Transverse, ℂ))
    (j : Fin 3) (k : Transverse) :
    physicalFourierIntegral (transversePartial j f) k =
      Complex.I * (k j : ℂ) * physicalFourierIntegral f k := by
  simpa only [transversePartial, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul] using
    physicalFourier_pderiv f (EuclideanSpace.single j 1) k

theorem physicalFourier_coordinate_second (f : 𝓢(Transverse, ℂ))
    (j : Fin 3) (k : Transverse) :
    physicalFourierIntegral (transversePartial j (transversePartial j f)) k =
      -((k j : ℂ) ^ 2) * physicalFourierIntegral f k := by
  simpa only [transversePartial, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul] using
    physicalFourier_pderiv_twice f (EuclideanSpace.single j 1) k

/-- At a fixed first coordinate, this is exactly
`-(partial_2 + i*b*x)^2 - partial_3^2 - partial_4^2 + v^2`. -/
def transverseMagnetic (b v x : ℝ) (f : 𝓢(Transverse, ℂ)) : 𝓢(Transverse, ℂ) :=
  (-1 : ℂ) • transversePartial 0 (transversePartial 0 f) +
    (-(2 * Complex.I * (b : ℂ) * (x : ℂ))) • transversePartial 0 f +
    (((b * x) ^ 2 : ℝ) : ℂ) • f +
    (-1 : ℂ) • transversePartial 1 (transversePartial 1 f) +
    (-1 : ℂ) • transversePartial 2 (transversePartial 2 f) +
    ((v ^ 2 : ℝ) : ℂ) • f

theorem physicalFourier_transverseMagnetic (b v x : ℝ)
    (f : 𝓢(Transverse, ℂ)) (k : Transverse) :
    physicalFourierIntegral (transverseMagnetic b v x f) k =
      ((((b * x + k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 + v ^ 2 : ℝ) : ℂ) *
        physicalFourierIntegral f k) := by
  unfold transverseMagnetic
  simp only [physicalFourier_schwartz_add, physicalFourier_schwartz_smul,
    physicalFourier_coordinate_derivative]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Public integral form of the existing genuine oscillator graph
identity. It is obtained from that graph and its actual mode representatives. -/
theorem landau_test_integral {b : ℝ} (hb : 0 < b) (n : ℕ)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    (∫ x, UV.RootMagnetic.normalizedLandauMode b n x *
      UV.RootMagnetic.landauDifferential b f x) =
      (UV.RootMagnetic.landauLevel b n : ℂ) *
        ∫ x, UV.RootMagnetic.normalizedLandauMode b n x * f x := by
  obtain ⟨B, H, _, hB, hGraph, hTest⟩ := UV.RootMagnetic.magnetic_fiber_operator hb
  obtain ⟨u, w, hu, hw, huw⟩ := hTest f hf hs
  have hInner (z : UV.RootMagnetic.LebesgueFiber) (g : ℝ → ℂ)
      (hz : ⇑z =ᵐ[volume] g) :
      ⟪B n, z⟫_ℂ = ∫ x, UV.RootMagnetic.normalizedLandauMode b n x * g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB n, hz] with x hx hz'
    rw [hx, hz', RCLike.inner_apply]
    simp only [UV.RootMagnetic.normalizedLandauMode, Complex.conj_ofReal]
    ring
  have h := (hGraph u w).mp huw n
  rw [hInner u f hu, hInner w _ hw] at h
  exact h

def shiftedLandauDifferential (b a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv f) x + (((b * x + a) ^ 2 : ℝ) : ℂ) * f x

/-- The centre shift comes from translation of an actual compact test;
both signs of the nonzero magnetic field are included through `abs b`. -/
theorem shifted_landau_test_integral {b : ℝ} (hb : b ≠ 0) (a : ℝ) (n : ℕ)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    (∫ x, UV.RootMagnetic.normalizedLandauMode |b| n (x + a / b) *
      shiftedLandauDifferential b a f x) =
      (UV.RootMagnetic.landauLevel |b| n : ℂ) *
        ∫ x, UV.RootMagnetic.normalizedLandauMode |b| n (x + a / b) * f x := by
  let g : ℝ → ℂ := fun x => f (x - a / b)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.sub contDiff_const)
  have hgs : HasCompactSupport g := by
    simpa only [g, Function.comp_def, sub_eq_add_neg] using
      hs.comp_homeomorph (Homeomorph.addRight (-(a / b)))
  have hdiff (x : ℝ) : UV.RootMagnetic.landauDifferential |b| g x =
      shiftedLandauDifferential b a f (x - a / b) := by
    have hderiv : deriv g = fun y => deriv f (y - a / b) := by
      funext y
      exact deriv_comp_sub_const f (a / b) y
    have hsecond : deriv (deriv g) x = deriv (deriv f) (x - a / b) := by
      rw [hderiv]
      exact deriv_comp_sub_const (deriv f) (a / b) x
    unfold UV.RootMagnetic.landauDifferential shiftedLandauDifferential
    rw [hsecond]
    have hpot : (|b| * x) ^ 2 = (b * (x - a / b) + a) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [hb]
      ring
    rw [hpot]
  have h := landau_test_integral (abs_pos.mpr hb) n g hg hgs
  simp_rw [hdiff] at h
  have hLeft := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y => UV.RootMagnetic.normalizedLandauMode |b| n y *
      shiftedLandauDifferential b a f (y - a / b)) (a / b)
  have hRight := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y => UV.RootMagnetic.normalizedLandauMode |b| n y * f (y - a / b)) (a / b)
  simpa only [add_sub_cancel_right, g] using hLeft.trans (h.trans (congrArg
    (fun z : ℂ => (UV.RootMagnetic.landauLevel |b| n : ℂ) * z) hRight.symm))

end UV.RootMagneticDifferentialCore

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the literal magnetic differential-identity audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticDifferentialCore.physicalFourier_pderiv,
    `UV.RootMagneticDifferentialCore.physicalFourier_pderiv_twice,
    `UV.RootMagneticDifferentialCore.physicalFourier_schwartz_add,
    `UV.RootMagneticDifferentialCore.physicalFourier_schwartz_smul,
    `UV.RootMagneticDifferentialCore.physicalFourier_coordinate_derivative,
    `UV.RootMagneticDifferentialCore.physicalFourier_coordinate_second,
    `UV.RootMagneticDifferentialCore.physicalFourier_transverseMagnetic,
    `UV.RootMagneticDifferentialCore.landau_test_integral,
    `UV.RootMagneticDifferentialCore.shifted_landau_test_integral
  ]
  for name in roots do
    unless env.contains name do throwError "Missing literal magnetic differential theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticDifferentialCore).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticDifferentialCore"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved literal magnetic differential axiom {name}"
  Lean.logInfo m!"Literal magnetic differential public roots: {roots.size}"
  Lean.logInfo m!"Literal magnetic differential compiled declarations: {names.length}"
  Lean.logInfo m!"Literal magnetic differential transitive axioms: {state.axioms.toList}"
