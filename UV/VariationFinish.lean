import UV.VariationFinishDomain

/-! Geometric transfer variations in the selected sector-plane operator
coordinates. The mass and depth are fixed. The generator can change its
spectral basis and spectral multiplicities. -/

noncomputable section
open MeasureTheory Set Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite orthonormal spectral resolution with lower endpoint a. -/
def SpectralLower (A : MatrixC ι) (a : ℝ) :=
  ∃ (U : unitary (MatrixC ι)) (f : ι → ℝ),
    A * U.val = U.val * diag f ∧ ∀ i, a ≤ f i

theorem spectral_lower {A : MatrixC ι} {a : ℝ} (ha : SpectralLower A a) :
    Gap A a := by
  intro t ht
  obtain ⟨U,f,h,hf⟩ := ha
  have he := intertwine A (diag f) U.val t
  rw [h, sub_self, insertion] at he
  simp only [mul_zero,zero_mul,intervalIntegral.integral_zero, sub_eq_zero] at he
  rw [← CStarRing.norm_mul_coe_unitary (heat A t) U,← he,CStarRing.norm_coe_unitary_mul]
  exact diagonal_gap hf t ht

/-- All three variations, without assuming a differentiable square-root
path. Only the base point requires a gap. -/
theorem finite_variation {A L : ℝ → MatrixC ι} {Q : MatrixC ι} {t M a : ℝ}
    (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (hp : 0 < a) (hg : SpectralLower (A t) a) (r : ℝ) :
    let V := ∫ v in Ioi (0:ℝ), heat (A t) v * Q * heat (A t) v
    let P := fun t v => heat (shift M (A t)) v
    HasDerivAt A V t ∧ A t*V+V*A t = Q ∧ ‖V‖ ≤ ‖Q‖/(2*a) ∧
    HasDerivAt (fun z => P z r)
      (-(∫ v in (0:ℝ)..r, P t (r-v) * V * P t v)) t := by
  have h : ∀ᶠ z in 𝓝 t, Contractive (heat (A z)) := by
    filter_upwards [hc] with z hz
    intro v hv
    simpa using spectral_lower hz v hv
  have hd := root_derivative hl hs h hp (spectral_lower hg)
  obtain ⟨h1,_,h2,h3⟩ := variation hd hl hs hp (spectral_lower hg) r
  exact ⟨hd,h1,h2,h3⟩

/-- A smooth nonnegative one-dimensional spectral path L(u)=u² need
not give a differentiable A at M=0. -/
theorem gapless_path :
    HasDerivAt (fun u : ℝ => u^2) 0 0 ∧
    (∀ u : ℝ, 0 ≤ u^2) ∧
    ¬ DifferentiableAt ℝ (fun u : ℝ => √(u^2)) 0 := by
  refine ⟨by simpa using (hasDerivAt_id' (0:ℝ)).pow 2, sq_nonneg, ?_⟩
  intro h
  have h₁ : HasDerivWithinAt (fun u : ℝ => √(u^2)) 1 (Ici 0) 0 :=
    (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt.congr (fun u hu => sqrt_sq hu) (by simp)
  have h₂ : HasDerivWithinAt (fun u : ℝ => √(u^2)) (-1) (Iic 0) 0 :=
    (hasDerivAt_id' (0:ℝ)).neg.hasDerivWithinAt.congr
      (fun u hu => by rw [sqrt_sq_eq_abs,abs_of_nonpos hu]; rfl) (by simp)
  have hu := uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici
  have hv := uniqueDiffOn_Iic (0:ℝ) 0 right_mem_Iic
  have hp := (h.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (h₁.derivWithin hu)
  have hm := (h.hasDerivAt.hasDerivWithinAt.derivWithin hv).symm.trans (h₂.derivWithin hv)
  linarith

end UV.VariationFinish
