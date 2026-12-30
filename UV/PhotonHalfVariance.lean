import UV.PhotonHalfMass
/-! Parameterize a path by its spatial variation measure. The projected Fourier
density per unit variation has norm at most one, including any clock history. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

variable {E Y : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Y} [IsFiniteMeasure μ]
local notation "F" => K × ℝ

def V (L : ℝ) (μ : Measure Y) (J : F → Y → E) :=
  ∫ p, density L p * ‖∫ y,J p y ∂μ‖^2 ∂(volume.prod volume)

theorem bound {J : F → Y → E} {L : ℝ} (hl : 0<L)
    (hJ : Measurable (Function.uncurry J))
    (hp : ∀ p,∀ᵐ y ∂μ,‖J p y‖ ≤ 1) :
    Integrable (fun p => density L p * ‖∫ y,J p y ∂μ‖^2) (volume.prod volume) ∧
    0 ≤ V L μ J ∧ V L μ J ≤ C L * (μ.real univ)^2 := by
  obtain ⟨hi,he⟩ := mass hl
  have hh : Measurable (fun p => ∫ y,J p y ∂μ) :=
    hJ.stronglyMeasurable.integral_prod_right'.measurable
  have h (p) : density L p * ‖∫ y,J p y ∂μ‖^2 ≤ density L p * (μ.real univ)^2 := by
    apply mul_le_mul_of_nonneg_left _ (d_pos _ _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    simpa using norm_integral_le_of_norm_le_const (hp p)
  have ha (p) := mul_nonneg (d_pos L p) (sq_nonneg ‖∫ y,J p y ∂μ‖)
  have hb := hi.mul_const ((μ.real univ)^2)
  have hc : Integrable (fun p => density L p * ‖∫ y,J p y ∂μ‖^2) (volume.prod volume) := by
    refine hb.mono' (hi.aestronglyMeasurable.mul
      (hh.norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (ha p)]
    exact h p
  refine ⟨hc,integral_nonneg ha,(integral_mono hc hb h).trans_eq ?_⟩
  rw [integral_mul_const,he]

/-- At every Fourier momentum the clock and spatial phase are unimodular.
The contraction is valid on the whole closed transverse subspace. -/
theorem contract {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Submodule ℂ H) [P.HasOrthogonalProjection] {a : H} (ha : ‖a‖≤1) (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) • P.starProjection a‖ ≤ 1 := by
  rw [norm_smul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero,Real.exp_zero,one_mul]
  exact (P.norm_starProjection_apply_le a).trans ha

end UV.PhotonHalf
