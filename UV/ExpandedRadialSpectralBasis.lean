import UV.ExpandedRadialOperatorForm

/-! The actual real Green eigenbasis is a complete complex Hilbert
basis after literal pointwise complexification. The same basis
diagonalizes the constructed singular operator, and its operator-domain
energy has the exact spectral expansion. -/

noncomputable section

open Set
open UV.CollarEigenmode
open scoped InnerProductSpace ComplexConjugate

namespace UV.ExpandedRadialOperator

theorem complexRadialBasis_orthonormal {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) :
    Orthonormal ℂ (fun i => complexEmbed (b i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_complexEmbed, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs <;> simp

theorem complexRadialBasis_orthogonal {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) :
    (Submodule.span ℂ (Set.range (fun i => complexEmbed (b i))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  have h (i : ι) : ⟪complexEmbed (b i), f⟫_ℂ = 0 :=
    hf _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr (i : ι) : ⟪b i, realPart f⟫_ℝ = 0 := by
    have hi := congrArg Complex.re (h i)
    simpa [complex_inner_decomposition] using hi
  have hi (i : ι) : ⟪b i, imagPart f⟫_ℝ = 0 := by
    have hi := congrArg Complex.im (h i)
    simpa [complex_inner_decomposition] using hi
  have hz (x : RealRadialL2) (hx : ∀ i, ⟪b i, x⟫_ℝ = 0) : x = 0 := by
    have hs : HasSum (fun _ : ι => (0 : RealRadialL2)) x := by
      simpa only [b.repr_apply_apply, hx, zero_smul] using b.hasSum_repr x
    exact hs.unique hasSum_zero
  apply complex_parts_ext
  · simpa only [map_zero] using hz (realPart f) hr
  · simpa only [map_zero] using hz (imagPart f) hi

def complexRadialBasis {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) :
    HilbertBasis ι ℂ ComplexRadialL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (complexRadialBasis_orthonormal b)
    (complexRadialBasis_orthogonal b)

theorem complexRadialBasis_apply {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (i : ι) :
    complexRadialBasis b i = complexEmbed (b i) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (complexRadialBasis_orthonormal b) (complexRadialBasis_orthogonal b)) i

theorem complexGreen_basis {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (i : ι) :
    complexGreen hc (complexRadialBasis b i) =
      (e i : ℂ) • complexRadialBasis b i := by
  rw [complexRadialBasis_apply, complexGreen_complexEmbed, he, map_smul]
  simp only [Complex.coe_smul]

theorem complexRadialOperator_eigenbasis {c : ℝ} (hc : 0 < c) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ),
      (∀ i, 0 < e i) ∧
      (∀ i, complexGreen hc (b i) = (e i : ℂ) • b i) ∧
      ∀ i, ∃ h : b i ∈ (complexRadialOperator hc).domain,
        complexRadialOperator hc ⟨b i, h⟩ = ((e i)⁻¹ : ℝ) • b i := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hc
  have hp (i : ι) : 0 < e i :=
    greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hce := complexGreen_basis hc b e he
  refine ⟨ι, complexRadialBasis b, e, hp, hce, ?_⟩
  intro i
  have hn : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hp i))
  have hm := eigenvector_mem_domain (complexGreen hc) (complexGreen_injective hc) hn (hce i)
  refine ⟨hm, ?_⟩
  have h := inverse_eigenvector (complexGreen hc) (complexGreen_injective hc) hn (hce i) hm
  simpa only [← Complex.ofReal_inv, Complex.coe_smul] using h

theorem complexGreen_basis_coeff {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (he : ∀ i, complexGreen hc (b i) = (e i : ℂ) • b i)
    (f : ComplexRadialL2) (i : ι) :
    b.repr (complexGreen hc f) i = (e i : ℂ) * b.repr f i := by
  simp only [b.repr_apply_apply]
  have h := complexGreen_symmetric hc (b i) f
  change ⟪complexGreen hc (b i), f⟫_ℂ = ⟪b i, complexGreen hc f⟫_ℂ at h
  rw [← h, he, inner_smul_left, Complex.conj_ofReal]

theorem complexRadialOperator_basis_coeff {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (hn : ∀ i, e i ≠ 0)
    (he : ∀ i, complexGreen hc (b i) = (e i : ℂ) • b i)
    (u : (complexRadialOperator hc).domain) (i : ι) :
    b.repr (complexRadialOperator hc u) i = (((e i)⁻¹ : ℝ) : ℂ) * b.repr (u : ComplexRadialL2) i := by
  have h := complexGreen_basis_coeff hc b e he (complexRadialOperator hc u) i
  rw [complexGreen_radialOperator] at h
  rw [Complex.ofReal_inv, h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hn i)), one_mul]

theorem radial_operator_form_spectral_energy {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℂ ComplexRadialL2) (e : ι → ℝ)
    (hn : ∀ i, e i ≠ 0)
    (he : ∀ i, complexGreen hc (b i) = (e i : ℂ) • b i)
    (u : (complexRadialOperator hc).domain) :
    HasSum (fun i => (e i)⁻¹ * ‖b.repr (u : ComplexRadialL2) i‖ ^ 2)
      (radialForm hc (radialOperator_formVector hc u) (radialOperator_formVector hc u)).re := by
  have h := (lp.hasSum_inner (b.repr (complexRadialOperator hc u))
    (b.repr (u : ComplexRadialL2))).mapL Complex.reCLM
  rw [b.repr.inner_map_map] at h
  rw [radialForm_represents_operator]
  convert h using 1
  ext i
  simp only [Complex.reCLM_apply,
    complexRadialOperator_basis_coeff hc b e hn he u i]
  change (e i)⁻¹ * ‖b.repr (u : ComplexRadialL2) i‖ ^ 2 =
    (⟪(((e i)⁻¹ : ℝ) : ℂ) • b.repr (u : ComplexRadialL2) i,
      b.repr (u : ComplexRadialL2) i⟫_ℂ).re
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun x : ℝ => (e i)⁻¹ * x)
    (norm_sq_eq_re_inner (𝕜 := ℂ) (b.repr (u : ComplexRadialL2) i))

end UV.ExpandedRadialOperator
