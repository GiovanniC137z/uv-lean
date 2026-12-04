import UV.CompletionRootMagneticCompactDifferentiation

/-! Actual first and second spatial derivatives of the normalized core
integrals. Compact-momentum dominated differentiation is proved in the
preceding module; these statements instantiate it with the literal
Hermite/Fourier integrands.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate ContDiff
open UV.RootMagneticPhysicalFourier UV.RootMagneticLandauTransform
open UV.RootMagneticSmoothCore UV.RootMagneticCoreRepresentatives
open UV.RootMagneticCompactDifferentiation

namespace UV.RootMagneticCoreDerivatives

def kernelIntegral (b : ℝ) (g : ℝ → ℂ) (f : CompactAmplitude)
    (x : ℝ) (y : Transverse) : ℂ :=
  ∫ k, Complex.exp ((inner ℝ y k : ℂ) * Complex.I) * (g (x + k 0 / b) * f.val k)
    ∂physicalMomentumMeasure Transverse

def momentumAmplitude (j : Fin 3) (f : CompactAmplitude) : CompactAmplitude := by
  let g : Transverse → ℂ := fun k => (Complex.I * (k j : ℂ)) * f.val k
  have hcoord : ContDiff ℝ ∞ (fun k : Transverse => (k j : ℝ)) :=
    (EuclideanSpace.proj j : Transverse →L[ℝ] ℝ).contDiff
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hcoord)).mul (f.val.smooth ⊤)
  have hs : HasCompactSupport g := f.property.mul_left
  exact ⟨hs.toSchwartzMap hg, hs⟩

theorem momentumAmplitude_apply (j : Fin 3) (f : CompactAmplitude) (k : Transverse) :
    (momentumAmplitude j f).val k = (Complex.I * (k j : ℂ)) * f.val k := rfl

theorem radial_kernel_hasDerivAt (b : ℝ) (g : ℝ → ℂ)
    (hg : Differentiable ℝ g) (hgc : Continuous g) (hg'c : Continuous (deriv g))
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) :
    HasDerivAt (fun r => kernelIntegral b g f r y)
      (kernelIntegral b (deriv g) f x y) x := by
  let F : ℝ → Transverse → ℂ := fun r k =>
    Complex.exp ((inner ℝ y k : ℂ) * Complex.I) * (g (r + k 0 / b) * f.val k)
  let F' : ℝ → Transverse → ℂ := fun r k =>
    Complex.exp ((inner ℝ y k : ℂ) * Complex.I) * (deriv g (r + k 0 / b) * f.val k)
  have hF : Continuous F.uncurry := by have hf := f.val.continuous; dsimp [F]; fun_prop
  have hF' : Continuous F'.uncurry := by have hf := f.val.continuous; dsimp [F']; fun_prop
  have hs : ∀ r k, k ∉ tsupport (f.val : Transverse → ℂ) → F r k = 0 := by
    intro r k hk
    simp only [F, image_eq_zero_of_notMem_tsupport hk, mul_zero]
  have hs' : ∀ r k, k ∉ tsupport (f.val : Transverse → ℂ) → F' r k = 0 := by
    intro r k hk
    simp only [F', image_eq_zero_of_notMem_tsupport hk, mul_zero]
  have hd (r : ℝ) (k : Transverse) : HasDerivAt (fun s => F s k) (F' r k) r := by
    have h := HasDerivAt.comp_add_const r (k 0 / b)
      (hg (r + k 0 / b)).hasDerivAt
    exact (h.mul_const (f.val k)).const_mul
      (Complex.exp ((inner ℝ y k : ℂ) * Complex.I))
  exact hasDerivAt_compact_integral (physicalMomentumMeasure Transverse)
    F F' (tsupport (f.val : Transverse → ℂ)) f.property hF hF' hs hs' hd x

theorem radial_kernel_second (b : ℝ) (g : ℝ → ℂ) (hg : ContDiff ℝ 2 g)
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) :
    deriv (deriv (fun r => kernelIntegral b g f r y)) x =
      kernelIntegral b (deriv (deriv g)) f x y := by
  have hg₁ : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hg₂ : Continuous (deriv (deriv g)) := (hg₁.deriv' : ContDiff ℝ 0 _).continuous
  have hd : deriv (fun r => kernelIntegral b g f r y) =
      fun r => kernelIntegral b (deriv g) f r y := by
    funext r
    exact (radial_kernel_hasDerivAt b g (hg.differentiable (by norm_num))
      hg.continuous hg₁.continuous f r y).deriv
  rw [hd]
  exact (radial_kernel_hasDerivAt b (deriv g) (hg₁.differentiable (by norm_num))
    hg₁.continuous hg₂ f x y).deriv

private theorem phase_line_hasDerivAt (y k : Transverse) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp
      ((inner ℝ (y + s • EuclideanSpace.single j 1) k : ℂ) * Complex.I))
      (Complex.exp ((inner ℝ (y + t • EuclideanSpace.single j 1) k : ℂ) * Complex.I) *
        (Complex.I * (k j : ℂ))) t := by
  have hInner : (fun s : ℝ => inner ℝ (y + s • EuclideanSpace.single j 1) k) =
      fun s => inner ℝ y k + s * k j := by
    funext s
    simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  have hd : HasDerivAt
      (fun s : ℝ => inner ℝ (y + s • EuclideanSpace.single j 1) k) (k j) t := by
    rw [hInner]
    simpa only [one_mul] using ((hasDerivAt_id t).mul_const (k j)).const_add (inner ℝ y k)
  convert (hd.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

theorem transverse_kernel_hasDerivAt (b : ℝ) (g : ℝ → ℂ) (hg : Continuous g)
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => kernelIntegral b g f x (y + s • EuclideanSpace.single j 1))
      (kernelIntegral b g (momentumAmplitude j f) x (y + t • EuclideanSpace.single j 1)) t := by
  let F : ℝ → Transverse → ℂ := fun s k =>
    Complex.exp ((inner ℝ (y + s • EuclideanSpace.single j 1) k : ℂ) * Complex.I) *
      (g (x + k 0 / b) * f.val k)
  let F' : ℝ → Transverse → ℂ := fun s k =>
    Complex.exp ((inner ℝ (y + s • EuclideanSpace.single j 1) k : ℂ) * Complex.I) *
      (g (x + k 0 / b) * (momentumAmplitude j f).val k)
  have hF : Continuous F.uncurry := by have hf := f.val.continuous; dsimp [F]; fun_prop
  have hF' : Continuous F'.uncurry := by
    have hf := (momentumAmplitude j f).val.continuous
    dsimp [F']; fun_prop
  have hs : ∀ s k, k ∉ tsupport (f.val : Transverse → ℂ) → F s k = 0 := by
    intro s k hk
    simp only [F, image_eq_zero_of_notMem_tsupport hk, mul_zero]
  have hs' : ∀ s k, k ∉ tsupport (f.val : Transverse → ℂ) → F' s k = 0 := by
    intro s k hk
    simp only [F', momentumAmplitude_apply, image_eq_zero_of_notMem_tsupport hk, mul_zero]
  have hd (s : ℝ) (k : Transverse) : HasDerivAt (fun a => F a k) (F' s k) s := by
    convert (phase_line_hasDerivAt y k j s).mul_const (g (x + k 0 / b) * f.val k) using 1
    dsimp [F', momentumAmplitude_apply]
    ring
  exact hasDerivAt_compact_integral (physicalMomentumMeasure Transverse)
    F F' (tsupport (f.val : Transverse → ℂ)) f.property hF hF' hs hs' hd t

theorem transverse_kernel_first (b : ℝ) (g : ℝ → ℂ) (hg : Continuous g)
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) (j : Fin 3) :
    deriv (fun t : ℝ => kernelIntegral b g f x (y + t • EuclideanSpace.single j 1)) 0 =
      kernelIntegral b g (momentumAmplitude j f) x y := by
  simpa only [zero_smul, add_zero] using
    (transverse_kernel_hasDerivAt b g hg f x y j 0).deriv

theorem transverse_kernel_second (b : ℝ) (g : ℝ → ℂ) (hg : Continuous g)
    (f : CompactAmplitude) (x : ℝ) (y : Transverse) (j : Fin 3) :
    deriv (deriv (fun t : ℝ => kernelIntegral b g f x (y + t • EuclideanSpace.single j 1))) 0 =
      kernelIntegral b g (momentumAmplitude j (momentumAmplitude j f)) x y := by
  have hd : deriv (fun t : ℝ => kernelIntegral b g f x (y + t • EuclideanSpace.single j 1)) =
      fun t => kernelIntegral b g (momentumAmplitude j f) x (y + t • EuclideanSpace.single j 1) := by
    funext t
    exact (transverse_kernel_hasDerivAt b g hg f x y j t).deriv
  rw [hd]
  exact transverse_kernel_first b g hg (momentumAmplitude j f) x y j

/-- The actual normalized complex Hermite function satisfies the
oscillator differential equation at every point. -/
theorem normalized_mode_eigen {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℝ) :
    -deriv (deriv (UV.RootMagnetic.normalizedLandauMode b n)) x +
      (((b * x) ^ 2 : ℝ) : ℂ) * UV.RootMagnetic.normalizedLandauMode b n x =
        (UV.RootMagnetic.landauLevel b n : ℂ) * UV.RootMagnetic.normalizedLandauMode b n x := by
  let u := UV.RootMagnetic.realLandauMode b n
  have hu : ContDiff ℝ 2 u := (UV.RootMagnetic.real_mode_smooth b n).of_le le_top
  have hu₁ : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hFirst : deriv (UV.RootMagnetic.normalizedLandauMode b n) =
      fun r => ((deriv u r : ℝ) : ℂ) := by
    funext r
    exact ((hu.differentiable (by norm_num) r).hasDerivAt.ofReal_comp).deriv
  have hSecond : deriv (deriv (UV.RootMagnetic.normalizedLandauMode b n)) x =
      ((deriv (deriv u) x : ℝ) : ℂ) := by
    rw [hFirst]
    exact ((hu₁.differentiable (by norm_num) x).hasDerivAt.ofReal_comp).deriv
  have hReal : -deriv (deriv u) x + (b * x) ^ 2 * u x =
      UV.RootMagnetic.landauLevel b n * u x := by
    unfold u UV.RootMagnetic.realLandauMode UV.RootMagnetic.landauLevel
    simp only [deriv_const_mul_field']
    linear_combination
      (Real.sqrt (Real.sqrt (2 * b) / Real.sqrt (2 * Real.pi)) /
        UV.RootMagnetic.factorialRoot n) * UV.RootMagnetic.rootFiberMode_eigen b hb n x
  rw [hSecond]
  change -((deriv (deriv u) x : ℝ) : ℂ) + (((b*x)^2 : ℝ) : ℂ) * ((u x : ℝ) : ℂ) =
    (UV.RootMagnetic.landauLevel b n : ℂ) * ((u x : ℝ) : ℂ)
  exact_mod_cast hReal

end UV.RootMagneticCoreDerivatives

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the actual magnetic core-derivative audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticCoreDerivatives.momentumAmplitude_apply,
    `UV.RootMagneticCoreDerivatives.radial_kernel_hasDerivAt,
    `UV.RootMagneticCoreDerivatives.radial_kernel_second,
    `UV.RootMagneticCoreDerivatives.transverse_kernel_hasDerivAt,
    `UV.RootMagneticCoreDerivatives.transverse_kernel_first,
    `UV.RootMagneticCoreDerivatives.transverse_kernel_second,
    `UV.RootMagneticCoreDerivatives.normalized_mode_eigen
  ]
  for name in roots do
    unless env.contains name do throwError "Missing actual magnetic core-derivative theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticCoreDerivatives).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticCoreDerivatives"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved actual magnetic core-derivative axiom {name}"
  Lean.logInfo m!"Actual magnetic core-derivative public roots: {roots.size}"
  Lean.logInfo m!"Actual magnetic core-derivative compiled declarations: {names.length}"
  Lean.logInfo m!"Actual magnetic core-derivative transitive axioms: {state.axioms.toList}"
