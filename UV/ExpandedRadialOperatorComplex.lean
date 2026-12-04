import UV.ExpandedRadialOperatorEnergy

/-!
Complexification on the actual complex-valued radial L² space.
The real and imaginary parts are continuous maps on L², so the
complex Green operator is constructed from the already verified real
integral operator without postulating a complexification equivalence.
-/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace ComplexConjugate

namespace UV.ExpandedRadialOperator

abbrev ComplexRadialL2 := Lp ℂ 2 radialMeasure

def realPart : ComplexRadialL2 →L[ℝ] RealRadialL2 :=
  Complex.reCLM.compLpL 2 radialMeasure

def imagPart : ComplexRadialL2 →L[ℝ] RealRadialL2 :=
  Complex.imCLM.compLpL 2 radialMeasure

def complexEmbed : RealRadialL2 →L[ℝ] ComplexRadialL2 :=
  Complex.ofRealCLM.compLpL 2 radialMeasure

theorem realPart_coe (f : ComplexRadialL2) :
    ∀ᵐ r ∂radialMeasure, realPart f r = (f r).re :=
  Complex.reCLM.coeFn_compLpL f

theorem imagPart_coe (f : ComplexRadialL2) :
    ∀ᵐ r ∂radialMeasure, imagPart f r = (f r).im :=
  Complex.imCLM.coeFn_compLpL f

theorem complexEmbed_coe (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, complexEmbed f r = (f r : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

@[simp] theorem realPart_complexEmbed (f : RealRadialL2) :
    realPart (complexEmbed f) = f := by
  apply Lp.ext
  filter_upwards [realPart_coe (complexEmbed f), complexEmbed_coe f] with r hr hs
  simp [hr, hs]

@[simp] theorem imagPart_complexEmbed (f : RealRadialL2) :
    imagPart (complexEmbed f) = 0 := by
  apply Lp.ext
  filter_upwards [imagPart_coe (complexEmbed f), complexEmbed_coe f,
    Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hs hz
  rw [hr, hz, hs]
  rfl

@[simp] theorem realPart_I_smul (f : ComplexRadialL2) :
    realPart (Complex.I • f) = -imagPart f := by
  apply Lp.ext
  filter_upwards [realPart_coe (Complex.I • f), Lp.coeFn_smul Complex.I f,
    imagPart_coe f, Lp.coeFn_neg (imagPart f)] with r hr hs hi hn
  rw [hr, hn, hs]
  simp [hi]

@[simp] theorem imagPart_I_smul (f : ComplexRadialL2) :
    imagPart (Complex.I • f) = realPart f := by
  apply Lp.ext
  filter_upwards [imagPart_coe (Complex.I • f), Lp.coeFn_smul Complex.I f,
    realPart_coe f] with r hr hs hi
  simp [hr, hs, hi]

theorem complex_parts_ext {f g : ComplexRadialL2}
    (hr : realPart f = realPart g) (hi : imagPart f = imagPart g) : f = g := by
  apply Lp.ext
  filter_upwards [realPart_coe f, realPart_coe g, imagPart_coe f, imagPart_coe g]
    with r hrf hrg hif hig
  apply Complex.ext
  · exact hrf.symm.trans ((congrArg (fun u : RealRadialL2 => u r) hr).trans hrg)
  · exact hif.symm.trans ((congrArg (fun u : RealRadialL2 => u r) hi).trans hig)

theorem complex_decomposition (f : ComplexRadialL2) :
    complexEmbed (realPart f) + Complex.I • complexEmbed (imagPart f) = f := by
  apply complex_parts_ext <;> simp

def complexGreenReal {c : ℝ} (hc : 0 < c) : ComplexRadialL2 →L[ℝ] ComplexRadialL2 :=
  (complexEmbed.comp (greenOperator hc)).comp realPart +
    Complex.I • (complexEmbed.comp (greenOperator hc)).comp imagPart

theorem complexGreenReal_apply {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    complexGreenReal hc f = complexEmbed (greenOperator hc (realPart f)) +
      Complex.I • complexEmbed (greenOperator hc (imagPart f)) := rfl

theorem complexGreenReal_I {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    complexGreenReal hc (Complex.I • f) = Complex.I • complexGreenReal hc f := by
  rw [complexGreenReal_apply, realPart_I_smul, imagPart_I_smul, map_neg, map_neg,
    complexGreenReal_apply, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact add_comm _ _

/-- The extension is genuinely complex-linear and continuous. -/
def complexGreen {c : ℝ} (hc : 0 < c) : ComplexRadialL2 →L[ℂ] ComplexRadialL2 where
  toFun := complexGreenReal hc
  map_add' := (complexGreenReal hc).map_add
  map_smul' z f := by
    rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul,
      complexGreenReal_I, RingHom.id_apply]
  cont := (complexGreenReal hc).continuous

theorem complexGreen_apply {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    complexGreen hc f = complexEmbed (greenOperator hc (realPart f)) +
      Complex.I • complexEmbed (greenOperator hc (imagPart f)) := rfl

@[simp] theorem realPart_complexGreen {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    realPart (complexGreen hc f) = greenOperator hc (realPart f) := by
  simp [complexGreen_apply]

@[simp] theorem imagPart_complexGreen {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    imagPart (complexGreen hc f) = greenOperator hc (imagPart f) := by
  simp [complexGreen_apply]

theorem complexGreen_injective {c : ℝ} (hc : 0 < c) : Function.Injective (complexGreen hc) := by
  intro f g h
  apply complex_parts_ext
  · apply greenOperator_injective hc
    simpa using congrArg realPart h
  · apply greenOperator_injective hc
    simpa using congrArg imagPart h

theorem inner_complexEmbed (f g : RealRadialL2) :
    ⟪complexEmbed f, complexEmbed g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ r, (⟪f r, g r⟫_ℝ : ℂ) ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [complexEmbed_coe f, complexEmbed_coe g] with r hf hg
      simp [hf, hg]
    _ = _ := integral_complex_ofReal

theorem complex_inner_decomposition (f g : ComplexRadialL2) :
    ⟪f, g⟫_ℂ =
      ((⟪realPart f, realPart g⟫_ℝ + ⟪imagPart f, imagPart g⟫_ℝ : ℝ) : ℂ) +
      ((⟪realPart f, imagPart g⟫_ℝ - ⟪imagPart f, realPart g⟫_ℝ : ℝ) : ℂ) * Complex.I := by
  calc
    _ = ⟪complexEmbed (realPart f) + Complex.I • complexEmbed (imagPart f),
      complexEmbed (realPart g) + Complex.I • complexEmbed (imagPart g)⟫_ℂ := by
        rw [complex_decomposition, complex_decomposition]
    _ = _ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_complexEmbed]
      apply Complex.ext <;> simp
      ring

theorem complexGreen_symmetric {c : ℝ} (hc : 0 < c) :
    (complexGreen hc).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪complexGreen hc f, g⟫_ℂ = ⟪f, complexGreen hc g⟫_ℂ
  rw [complex_inner_decomposition, complex_inner_decomposition]
  simp only [realPart_complexGreen, imagPart_complexGreen]
  have hs (a b : RealRadialL2) :
      ⟪greenOperator hc a, b⟫_ℝ = ⟪a, greenOperator hc b⟫_ℝ :=
    greenOperator_symmetric hc a b
  simp only [hs]

theorem complexGreen_nonneg {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    0 ≤ (⟪complexGreen hc f, f⟫_ℂ).re := by
  rw [complex_inner_decomposition]
  simp only [realPart_complexGreen, imagPart_complexGreen, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  exact add_nonneg (greenOperator_nonneg hc _) (greenOperator_nonneg hc _)

theorem complexGreen_isPositive {c : ℝ} (hc : 0 < c) : (complexGreen hc).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
  exact ⟨complexGreen_symmetric hc, complexGreen_nonneg hc⟩

theorem complexGreen_compact {c : ℝ} (hc : 0 < c) : IsCompactOperator (complexGreen hc) := by
  have h := (greenOperator_compact hc).clm_comp complexEmbed
  exact (h.comp_clm realPart).add ((h.comp_clm imagPart).smul Complex.I)

/-- A genuine unbounded operator on the complex radial quantum Hilbert
space, with the actual complex Green range as its domain. -/
def complexRadialOperator {c : ℝ} (hc : 0 < c) : ComplexRadialL2 →ₗ.[ℂ] ComplexRadialL2 :=
  inverseOperator (complexGreen hc) (complexGreen_injective hc)

theorem complexRadialOperator_dense_domain {c : ℝ} (hc : 0 < c) :
    Dense ((complexRadialOperator hc).domain : Set ComplexRadialL2) :=
  inverse_domain_dense _ (complexGreen_injective hc) (complexGreen_symmetric hc)

theorem complexRadialOperator_selfAdjoint {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (complexRadialOperator hc) :=
  inverse_selfAdjoint _ (complexGreen_injective hc) (complexGreen_symmetric hc)

theorem complexRadialOperator_closed {c : ℝ} (hc : 0 < c) :
    (complexRadialOperator hc).IsClosed :=
  (complexRadialOperator_selfAdjoint hc).isClosed

theorem complexGreen_radialOperator {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) :
    complexGreen hc (complexRadialOperator hc u) = u :=
  green_inverse _ (complexGreen_injective hc) u

theorem complexRadialOperator_green {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    complexRadialOperator hc (rangeVector (complexGreen hc) f) = f :=
  inverse_green _ (complexGreen_injective hc) f

theorem complexRadialOperator_nonneg {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) :
    0 ≤ (⟪complexRadialOperator hc u, (u : ComplexRadialL2)⟫_ℂ).re := by
  rw [← complexGreen_radialOperator hc u]
  change 0 ≤ RCLike.re
    (⟪complexRadialOperator hc u, complexGreen hc (complexRadialOperator hc u)⟫_ℂ)
  rw [inner_re_symm]
  exact complexGreen_nonneg hc (complexRadialOperator hc u)

end UV.ExpandedRadialOperator
