import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

/-! The fixed-carrier geometric identities in the early framework section.
The ambient quadratic form and affine embedding are literal; the label is
not discarded when the unlabelled image is compared. No momentum-support
condition is inferred from a Fourier restriction. -/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace UV

abbrev LockedSpatialSpace := EuclideanSpace ℝ (Fin 3)

def lockedCarrierProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G X : E) : E := X - ⟪G, X⟫ • G

def lockedCarrierEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E) (b : ℝ) (x : ℝ × LockedSpatialSpace) : E × LockedSpatialSpace :=
  ((x.1 + b) • G, x.2)

def ambientLockedQuadratic {E : Type*} [NormedAddCommGroup E]
    (x : E × LockedSpatialSpace) : ℝ := ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2

def intrinsicLockedQuadratic (x : ℝ × LockedSpatialSpace) : ℝ := x.1 ^ 2 - ‖x.2‖ ^ 2

theorem locked_carrier_component {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (t : ℝ) :
    ⟪G, t • G⟫ = t := by
  simp [inner_smul_right, real_inner_self_eq_norm_sq, hG]

theorem locked_projection_of_aligned {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (t : ℝ) :
    lockedCarrierProjection G (t • G) = 0 := by
  simp [lockedCarrierProjection, locked_carrier_component hG]

theorem locked_projection_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G X : E) :
    lockedCarrierProjection G X = 0 ↔ X = ⟪G, X⟫ • G :=
  sub_eq_zero

theorem locked_projection_zero_iff_aligned {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (X : E) :
    lockedCarrierProjection G X = 0 ↔ ∃ t : ℝ, X = t • G := by
  constructor
  · intro h
    exact ⟨⟪G, X⟫, (locked_projection_zero_iff G X).mp h⟩
  · rintro ⟨t, rfl⟩
    exact locked_projection_of_aligned hG t

theorem running_carrier_normalization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (p : ℝ) :
    (‖p • G‖)⁻¹ • (p • G) = Real.sign p • G := by
  rw [norm_smul, hG, mul_one, Real.norm_eq_abs, smul_smul]
  congr 1
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [abs_of_neg hp, Real.sign_of_neg hp]
    field_simp [hp.ne]
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp, inv_mul_cancel₀ hp.ne']

theorem running_carrier_reversal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (p : ℝ) :
    (‖(-p) • G‖)⁻¹ • ((-p) • G) = -((‖p • G‖)⁻¹ • (p • G)) := by
  rw [running_carrier_normalization hG, running_carrier_normalization hG, Real.sign_neg,
    neg_smul]

theorem locked_projection_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (X : E) :
    ⟪G, lockedCarrierProjection G X⟫ = 0 := by
  simp [lockedCarrierProjection, inner_sub_right, locked_carrier_component hG]

theorem locked_projection_idempotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (X : E) :
    lockedCarrierProjection G (lockedCarrierProjection G X) =
      lockedCarrierProjection G X := by
  rw [lockedCarrierProjection, locked_projection_orthogonal hG]
  simp

theorem locked_embedding_satisfies_constraint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (b : ℝ)
    (x : ℝ × LockedSpatialSpace) :
    lockedCarrierProjection G (lockedCarrierEmbedding G b x).1 = 0 :=
  locked_projection_of_aligned hG (x.1 + b)

theorem locked_embedding_coordinate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (b : ℝ)
    (x : ℝ × LockedSpatialSpace) :
    ⟪G, (lockedCarrierEmbedding G b x).1⟫ - b = x.1 := by
  rw [lockedCarrierEmbedding, locked_carrier_component hG]
  ring

theorem locked_embedding_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (b : ℝ) :
    Function.Injective (lockedCarrierEmbedding G b) := by
  intro x y h
  apply Prod.ext
  · have hc := congrArg (fun z : E × LockedSpatialSpace => ⟪G, z.1⟫ - b) h
    simpa only [locked_embedding_coordinate hG] using hc
  · exact congrArg (fun z : E × LockedSpatialSpace => z.2) h

/-- Translating a complete carrier line along itself leaves its unlabelled
ambient image unchanged; this theorem makes no identification of fibre labels. -/
theorem locked_embedding_range_independent_offset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E) (b c : ℝ) :
    range (lockedCarrierEmbedding G b) = range (lockedCarrierEmbedding G c) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(x.1 + b - c, x.2), ?_⟩
    simp [lockedCarrierEmbedding]
  · rintro ⟨x, rfl⟩
    refine ⟨(x.1 + c - b, x.2), ?_⟩
    simp [lockedCarrierEmbedding]

/-- The literal difference of two affine embedded events is the linear
tangent embedding; the offset cancels before the metric is evaluated. -/
theorem locked_embedding_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E) (b : ℝ) (x y : ℝ × LockedSpatialSpace) :
    lockedCarrierEmbedding G b x - lockedCarrierEmbedding G b y =
      ((x.1 - y.1) • G, x.2 - y.2) := by
  ext
  · simp only [lockedCarrierEmbedding, Prod.fst_sub, ← sub_smul]
    congr 1
    ring
  · rfl

/-- Pulling back the ambient quadratic form gives the canonically normalized
Lorentzian form with exactly one time direction, for every ambient dimension. -/
theorem locked_metric_pullback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (b : ℝ)
    (x y : ℝ × LockedSpatialSpace) :
    ambientLockedQuadratic
      (lockedCarrierEmbedding G b x - lockedCarrierEmbedding G b y) =
      intrinsicLockedQuadratic (x - y) := by
  rw [locked_embedding_sub]
  simp [ambientLockedQuadratic, intrinsicLockedQuadratic, norm_smul, hG,
    Real.norm_eq_abs, sq_abs]

theorem locked_momentum_phase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : E} (hG : ‖G‖ = 1) (p X b : ℝ) :
    ⟪p • G, (X + b) • G⟫ = p * (X + b) := by
  simp [inner_smul_left, locked_carrier_component hG]

/-- The pullback of the Fourier phase uses the carrier component even before
the independent momentum-alignment condition is imposed. -/
theorem locked_ambient_momentum_phase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G p : E) (X b : ℝ) :
    ⟪p, (X + b) • G⟫ = ⟪G, p⟫ * (X + b) := by
  rw [inner_smul_right, real_inner_comm p G]
  ring

theorem signed_clock_readout {σ c t : ℝ} (hσ : σ ^ 2 = 1) (hc : c ≠ 0) :
    σ * (σ * c * t) / c = t := by
  field_simp
  simp [hσ]

theorem signed_clock_positive_jacobian {σ c : ℝ} (hσ : σ ^ 2 = 1) (hc : 0 ≤ c) :
    |σ * c| = c := by
  have hs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  rw [abs_mul, hs, one_mul, abs_of_nonneg hc]

/-- The positive one-dimensional volume element transforms by c, in either
clock orientation. This is an actual Lebesgue change of variables. -/
theorem signed_clock_volume_change {σ c : ℝ} (hσ : σ ^ 2 = 1) (hc : 0 < c)
    (f : ℝ → ℝ) :
    c * (∫ t : ℝ, f (σ * c * t)) = ∫ X : ℝ, f X := by
  rw [Measure.integral_comp_mul_left f (σ * c), abs_inv,
    signed_clock_positive_jacobian hσ hc.le, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- The normalized equal-component carrier in the source's diagonal chart. -/
def equalComponentCarrier (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun _ => (Real.sqrt (K : ℝ))⁻¹)

theorem equalComponentCarrier_norm {K : ℕ} [NeZero K] :
    ‖equalComponentCarrier K‖ = 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (NeZero.pos K)
  have hs : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp only [equalComponentCarrier, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow]
  rw [inv_pow, Real.sq_sqrt hK.le, mul_inv_cancel₀ hK.ne']

theorem equalComponentCarrier_component (K : ℕ) (p : EuclideanSpace ℝ (Fin K)) :
    ⟪equalComponentCarrier K, p⟫ =
      (Real.sqrt (K : ℝ))⁻¹ * ∑ j : Fin K, p j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, equalComponentCarrier, dotProduct,
    Finset.sum_mul, mul_comm]

theorem equalComponentCarrier_diagonal_coordinate {K : ℕ} [NeZero K] (t b : ℝ) :
    ⟪equalComponentCarrier K, (WithLp.toLp 2 (fun _ : Fin K => t) :
      EuclideanSpace ℝ (Fin K))⟫ - b = Real.sqrt (K : ℝ) * t - b := by
  rw [equalComponentCarrier_component]
  simp only [PiLp.toLp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hK : (0 : ℝ) < K := by exact_mod_cast (NeZero.pos K)
  have hs := Real.sq_sqrt hK.le
  have hne := (Real.sqrt_pos.mpr hK).ne'
  field_simp
  nlinarith [congrArg (fun r : ℝ => r * t) hs]

/-- The Fourier transform of a scalar profile on the bare diagonal depends
on the sum of the ambient momenta, not on their equality. This integral
identity is separate from the unweighted tempered-distribution limit. -/
theorem diagonal_profile_fourier_sum {K : ℕ} (κ : Fin K → ℝ) (f : ℝ → ℂ) :
    (∫ t : ℝ, Complex.exp (-Complex.I * (∑ j : Fin K, (κ j : ℂ) * t)) * f t) =
      ∫ t : ℝ, Complex.exp (-Complex.I * ((∑ j : Fin K, κ j : ℝ) : ℂ) * t) * f t := by
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  push_cast
  rw [← Finset.sum_mul]
  ring

end UV
