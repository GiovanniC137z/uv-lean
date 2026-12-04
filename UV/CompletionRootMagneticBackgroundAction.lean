import UV.CompletionRootMagneticCovariantSchwartz
import Mathlib.LinearAlgebra.CrossProduct

/-! The actual background-subtracted constant-Cartan action along a
charged Schwartz variation. At each point the charged plane is ℂ and
its commutator has Cartan component Im(conj(a)*b). The constant
background is subtracted before integration, so no infinite-volume
constant is treated as an L² vector. The resulting second derivative
is the concrete covariant Feynman-gauge Hessian.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open UV.RootMagneticFreeGraph UV.RootMagneticCovariantSchwartz

namespace UV.RootMagneticBackgroundAction

def chargedColor (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, 0]

def cartanColor (c : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, c]

def colorBracket (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem colorBracket_charged (z w : ℂ) :
    colorBracket (chargedColor z) (chargedColor w) = cartanColor ((conj z * w).im) := by
  ext i
  fin_cases i <;> simp [colorBracket, chargedColor, cartanColor, crossProduct,
    Complex.mul_im]
  ring

theorem colorBracket_cartan (c : ℝ) (z : ℂ) :
    colorBracket (cartanColor c) (chargedColor z) = chargedColor (Complex.I * (c : ℂ) * z) := by
  ext i
  fin_cases i <;> simp [colorBracket, chargedColor, cartanColor, crossProduct,
    Complex.mul_re, Complex.mul_im]

def complexPairing : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

def cartanPairing : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp complexPairing

def pairedTest (f g : 𝓢(FourSpace, ℂ)) : 𝓢(FourSpace, ℂ) :=
  SchwartzMap.bilinLeftCLM complexPairing g.hasTemperateGrowth f

def cartanBracket (f g : 𝓢(FourSpace, ℂ)) : 𝓢(FourSpace, ℝ) :=
  SchwartzMap.bilinLeftCLM cartanPairing g.hasTemperateGrowth f

theorem pairedTest_apply (f g : 𝓢(FourSpace, ℂ)) (x : FourSpace) :
    pairedTest f g x = conj (f x) * g x := rfl

theorem cartanBracket_apply (f g : 𝓢(FourSpace, ℂ)) (x : FourSpace) :
    cartanBracket f g x = (conj (f x) * g x).im := rfl

theorem test_norm_square_integral (f : 𝓢(FourSpace, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) = ‖testEmbedding f‖ ^ 2 := by
  rw [← UV.RootMagneticProductL2.integral_square_norm (testEmbedding f)]
  exact integral_congr_ae ((testEmbedding_ae f).symm.mono
    (fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he))

private theorem curvature_pairing_re (c : ℝ) (f g : 𝓢(FourSpace, ℂ)) :
    (⟪(Complex.I * (c : ℂ)) • testEmbedding f, testEmbedding g⟫_ℂ).re =
      ∫ x, c * cartanBracket f g x := by
  rw [inner_smul_left, testEmbedding_inner]
  have hi : Integrable (fun x => conj (f x) * g x) := (pairedTest f g).integrable
  have hc (z : ℂ) : (conj (Complex.I * (c : ℂ)) * z).re = c * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hc, integral_const_mul]
  congr 1
  exact (integral_im hi).symm

theorem curvature_pairing_integral (c : ℝ) (f g : 𝓢(FourSpace, ℂ)) :
    ⟪(Complex.I * (c : ℂ)) • testEmbedding f, testEmbedding g⟫_ℝ =
      ∫ x, c * cartanBracket f g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (Complex.I * (c : ℂ)) (testEmbedding f),
    testEmbedding_ae f, testEmbedding_ae g] with x hs hf hg
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hs, hf, hg, cartanBracket_apply]
  change Complex.re (g x * conj ((Complex.I * (c : ℂ)) * f x)) = _
  simp [Complex.mul_re, Complex.mul_im]
  ring

def linearCurvature (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ))
    (i j : Fin 5) : 𝓢(FourSpace, ℂ) :=
  covariantDerivative b v i (a j) - covariantDerivative b v j (a i)

def gaugeDivergence (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) : 𝓢(FourSpace, ℂ) :=
  ∑ i, covariantDerivative b v i (a i)

/-- Pointwise curvature in the two charged real directions and the
Cartan direction: Fbar+t*Dbar(a)+t²[a,a]. -/
def colorCurvature (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ))
    (i j : Fin 5) (t : ℝ) (x : FourSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t * (linearCurvature b v a i j x).re,
    t * (linearCurvature b v a i j x).im,
    curvatureCoefficient b i j + t ^ 2 * cartanBracket (a i) (a j) x]

theorem colorCurvature_expansion (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ))
    (i j : Fin 5) (t : ℝ) (x : FourSpace) :
    colorCurvature b v a i j t x = cartanColor (curvatureCoefficient b i j) +
      t • chargedColor (linearCurvature b v a i j x) +
        t ^ 2 • colorBracket (chargedColor (a i x)) (chargedColor (a j x)) := by
  rw [colorBracket_charged]
  ext k
  fin_cases k <;> simp [colorCurvature, chargedColor, cartanColor, cartanBracket_apply]

theorem curvature_density_difference (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ))
    (i j : Fin 5) (t : ℝ) (x : FourSpace) :
    ‖colorCurvature b v a i j t x‖ ^ 2 - (curvatureCoefficient b i j) ^ 2 =
      t ^ 2 * ‖linearCurvature b v a i j x‖ ^ 2 +
        (2 * t ^ 2) * (curvatureCoefficient b i j * cartanBracket (a i) (a j) x) +
          t ^ 4 * (cartanBracket (a i) (a j) x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [colorCurvature, PiLp.toLp_apply, Matrix.cons_val_zero,
    Real.norm_eq_abs, sq_abs]
  dsimp
  ring

theorem curvature_density_difference_integrable (b v : ℝ)
    (a : Fin 5 → 𝓢(FourSpace, ℂ)) (i j : Fin 5) (t : ℝ) :
    Integrable (fun x => ‖colorCurvature b v a i j t x‖ ^ 2 -
      (curvatureCoefficient b i j) ^ 2) := by
  have hL := (memLp_two_iff_integrable_sq_norm
    (linearCurvature b v a i j).continuous.aestronglyMeasurable).mp
      ((linearCurvature b v a i j).memLp 2 volume)
  have hQ := (cartanBracket (a i) (a j)).integrable (μ := volume) |>.const_mul (curvatureCoefficient b i j)
  have hQ2 := ((cartanBracket (a i) (a j)).memLp 2 volume).integrable_sq
  simpa only [curvature_density_difference] using
    ((hL.const_mul (t ^ 2)).add (hQ.const_mul (2 * t ^ 2))).add (hQ2.const_mul (t ^ 4))

def actualBackgroundAction (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∑ i, ∑ j,
    ∫ x, ‖colorCurvature b v a i j t x‖ ^ 2 - (curvatureCoefficient b i j) ^ 2) +
    t ^ 2 / 2 * ‖testEmbedding (gaugeDivergence b v a)‖ ^ 2

def actualQuadraticForm (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) : ℝ :=
  (∑ i, ∑ j, ‖testEmbedding (linearCurvature b v a i j)‖ ^ 2) / 2 +
    ‖testEmbedding (gaugeDivergence b v a)‖ ^ 2 +
      ∑ i, ∑ j, ∫ x, curvatureCoefficient b i j * cartanBracket (a i) (a j) x

theorem actualBackgroundAction_polynomial (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ))
    (t : ℝ) :
    actualBackgroundAction b v a t =
      t ^ 2 / 2 * actualQuadraticForm b v a +
        t ^ 4 / 4 * (∑ i, ∑ j, ∫ x, (cartanBracket (a i) (a j) x) ^ 2) := by
  have hOne (i j : Fin 5) :
      (∫ x, ‖colorCurvature b v a i j t x‖ ^ 2 - (curvatureCoefficient b i j) ^ 2) =
        t ^ 2 * ‖testEmbedding (linearCurvature b v a i j)‖ ^ 2 +
          (2 * t ^ 2) * (∫ x, curvatureCoefficient b i j * cartanBracket (a i) (a j) x) +
            t ^ 4 * ∫ x, (cartanBracket (a i) (a j) x) ^ 2 := by
    have hL := (memLp_two_iff_integrable_sq_norm
      (linearCurvature b v a i j).continuous.aestronglyMeasurable).mp
        ((linearCurvature b v a i j).memLp 2 volume)
    have hQ := (cartanBracket (a i) (a j)).integrable (μ := volume) |>.const_mul (curvatureCoefficient b i j)
    have hQ2 := ((cartanBracket (a i) (a j)).memLp 2 volume).integrable_sq
    simp_rw [curvature_density_difference]
    erw [integral_add ((hL.const_mul (t ^ 2)).add (hQ.const_mul (2 * t ^ 2)))
      (hQ2.const_mul (t ^ 4)),
      integral_add (hL.const_mul (t ^ 2)) (hQ.const_mul (2 * t ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      test_norm_square_integral]
    rw [integral_const_mul]
  unfold actualBackgroundAction
  simp_rw [hOne, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold actualQuadraticForm
  ring

theorem actualQuadraticForm_eq_feynman (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) :
    actualQuadraticForm b v a =
      UV.RootMagnetic.rootFeynmanForm (testCovariant b v) (fun i => testEquiv (a i))
        (testCurvature b) := by
  have hL (i j : Fin 5) :
      UV.RootMagnetic.rootLinearCurvature (testCovariant b v) (fun i => testEquiv (a i)) i j =
        testEquiv (linearCurvature b v a i j) := by
    simp only [UV.RootMagnetic.rootLinearCurvature, testCovariant_equiv,
      linearCurvature, map_sub]
  have hG : (∑ i, testCovariant b v i (testEquiv (a i))) =
      testEquiv (gaugeDivergence b v a) := by
    simp only [testCovariant_equiv, gaugeDivergence, map_sum]
  have hR (i j : Fin 5) :
      ⟪testCurvature b i j (testEquiv (a i)), testEquiv (a j)⟫_ℝ =
        ∫ x, curvatureCoefficient b i j * cartanBracket (a i) (a j) x := by
    exact curvature_pairing_re _ _ _
  unfold UV.RootMagnetic.rootFeynmanForm
  simp only [hL, hG, hR]
  rfl

theorem actualBackgroundAction_second (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) :
    deriv (deriv (actualBackgroundAction b v a)) 0 = actualQuadraticForm b v a := by
  let q := actualQuadraticForm b v a
  let r := ∑ i, ∑ j, ∫ x, (cartanBracket (a i) (a j) x) ^ 2
  let P : Polynomial ℝ := Polynomial.C (q / 2) * Polynomial.X ^ 2 +
    Polynomial.C (r / 4) * Polynomial.X ^ 4
  have he (t : ℝ) : actualBackgroundAction b v a t = P.eval t := by
    rw [actualBackgroundAction_polynomial]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp [q, r]
    ring
  rw [funext he, show deriv (fun t => P.eval t) = _ from funext (fun t => P.deriv (x := t)),
    P.derivative.deriv]
  simp [P, Polynomial.derivative_mul, Polynomial.derivative_pow, q]

/-- Concrete background-subtracted Yang--Mills plus Feynman-gauge
second variation, with integration by parts and curvature proved for
the specified constant Cartan background. -/
theorem concrete_background_action_hessian (b v : ℝ) (a : Fin 5 → 𝓢(FourSpace, ℂ)) :
    deriv (deriv (actualBackgroundAction b v a)) 0 =
      ∑ j, ⟪testEquiv (a j), UV.RootMagnetic.rootVectorHessian
        (testCovariant b v) (testCurvature b) (fun i => testEquiv (a i)) j⟫_ℝ := by
  rw [actualBackgroundAction_second, actualQuadraticForm_eq_feynman,
    concrete_feynman_hessian]

end UV.RootMagneticBackgroundAction

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the background-subtracted action audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticBackgroundAction.colorBracket_charged,
    `UV.RootMagneticBackgroundAction.colorBracket_cartan,
    `UV.RootMagneticBackgroundAction.pairedTest_apply,
    `UV.RootMagneticBackgroundAction.cartanBracket_apply,
    `UV.RootMagneticBackgroundAction.test_norm_square_integral,
    `UV.RootMagneticBackgroundAction.curvature_pairing_integral,
    `UV.RootMagneticBackgroundAction.colorCurvature_expansion,
    `UV.RootMagneticBackgroundAction.curvature_density_difference,
    `UV.RootMagneticBackgroundAction.curvature_density_difference_integrable,
    `UV.RootMagneticBackgroundAction.actualBackgroundAction_polynomial,
    `UV.RootMagneticBackgroundAction.actualQuadraticForm_eq_feynman,
    `UV.RootMagneticBackgroundAction.actualBackgroundAction_second,
    `UV.RootMagneticBackgroundAction.concrete_background_action_hessian
  ]
  for name in roots do
    unless env.contains name do throwError "Missing background-subtracted action theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticBackgroundAction).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticBackgroundAction"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved background-subtracted action axiom {name}"
  Lean.logInfo m!"Background-subtracted action public roots: {roots.size}"
  Lean.logInfo m!"Background-subtracted action compiled declarations: {names.length}"
  Lean.logInfo m!"Background-subtracted action transitive axioms: {state.axioms.toList}"
