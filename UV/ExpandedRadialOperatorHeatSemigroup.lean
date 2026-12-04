import UV.ExpandedRadialOperatorHeatMultiplier
import UV.ExpandedRadialSpectralBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The spectral heat operators are defined on the whole Hilbert space,
form a strongly continuous positive self-adjoint contraction semigroup
for nonnegative times, and act on the literal radial eigenbasis with
the reciprocal Green eigenvalues. Negative times are extended by the
identity solely to give a total continuous parameterization.
-/

noncomputable section

open Set Filter
open UV.CollarEigenmode
open scoped InnerProductSpace Topology

namespace UV.ExpandedRadialOperator

def heatCoefficient (rate t : ℝ) : ℝ := Real.exp (-(max t 0 * rate))

theorem heatCoefficient_nonneg (rate t : ℝ) : 0 ≤ heatCoefficient rate t := Real.exp_nonneg _

theorem heatCoefficient_le_one {rate : ℝ} (hrate : 0 ≤ rate) (t : ℝ) :
    heatCoefficient rate t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) hrate))

theorem heatCoefficient_of_nonneg (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    heatCoefficient rate t = Real.exp (-(t*rate)) := by rw [heatCoefficient, max_eq_left ht]

theorem heatCoefficient_continuous (rate : ℝ) : Continuous (heatCoefficient rate) := by
  unfold heatCoefficient
  fun_prop

section Generic

variable {ι 𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem heatCoefficient_norm_le_one {rate : ℝ} (hrate : 0 ≤ rate) (t : ℝ) :
    ‖(heatCoefficient rate t : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_ofReal, abs_of_nonneg (heatCoefficient_nonneg rate t)]
  exact heatCoefficient_le_one hrate t

def spectralHeat (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) : E →L[𝕜] E :=
  spectralMultiplier b (fun i => (heatCoefficient (rate i) t : 𝕜))
    (fun i => heatCoefficient_norm_le_one (hrate i) t)

theorem spectralHeat_repr (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) (x : E) (i : ι) :
    b.repr (spectralHeat b rate hrate t x) i =
      (heatCoefficient (rate i) t : 𝕜) * b.repr x i :=
  spectralMultiplier_repr b _ _ x i

theorem spectralHeat_norm (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) (x : E) :
    ‖spectralHeat b rate hrate t x‖ ≤ ‖x‖ := spectralMultiplier_norm b _ _ x

theorem spectralHeat_injective (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) :
    Function.Injective (spectralHeat b rate hrate t) := by
  intro x y h
  apply b.repr.injective
  apply lp.ext
  funext i
  have hi := congrArg (fun z => b.repr z i) h
  change b.repr (spectralHeat b rate hrate t x) i =
    b.repr (spectralHeat b rate hrate t y) i at hi
  rw [spectralHeat_repr, spectralHeat_repr] at hi
  apply mul_left_cancel₀ _ hi
  exact RCLike.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem spectralHeat_on_basis (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    spectralHeat b rate hrate t (b i) = (Real.exp (-(t*rate i)) : 𝕜) • b i := by
  rw [spectralHeat, spectralMultiplier_on_basis, heatCoefficient_of_nonneg _ ht]

theorem spectralHeat_zero (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) : spectralHeat b rate hrate 0 = ContinuousLinearMap.id 𝕜 E := by
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralHeat_repr]
  simp only [heatCoefficient, max_self, zero_mul, neg_zero, Real.exp_zero,
    RCLike.ofReal_one, one_mul, ContinuousLinearMap.id_apply]

theorem spectralHeat_add (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    spectralHeat b rate hrate (t+s) = (spectralHeat b rate hrate t).comp (spectralHeat b rate hrate s) := by
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  simp only [ContinuousLinearMap.comp_apply, spectralHeat_repr,
    heatCoefficient_of_nonneg _ (add_nonneg ht hs),
    heatCoefficient_of_nonneg _ ht, heatCoefficient_of_nonneg _ hs]
  rw [show -((t+s)*rate i) = -(t*rate i) + -(s*rate i) by ring, Real.exp_add, RCLike.ofReal_mul]
  ring

theorem spectralHeat_continuous (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (x : E) : Continuous (fun t : ℝ => spectralHeat b rate hrate t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact spectralMultiplier_tendsto b
    (fun s i => (heatCoefficient (rate i) s : 𝕜))
    (fun i => (heatCoefficient (rate i) t : 𝕜))
    (fun s i => heatCoefficient_norm_le_one (hrate i) s)
    (fun i => heatCoefficient_norm_le_one (hrate i) t)
    (fun i => (RCLike.continuous_ofReal.comp
      (heatCoefficient_continuous (rate i))).continuousAt.tendsto) x

theorem spectralHeat_symmetric (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) : (spectralHeat b rate hrate t).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪spectralHeat b rate hrate t x, y⟫_𝕜 = ⟪x, spectralHeat b rate hrate t y⟫_𝕜
  rw [← b.repr.inner_map_map (spectralHeat b rate hrate t x) y,
    ← b.repr.inner_map_map x (spectralHeat b rate hrate t y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [spectralHeat_repr, spectralHeat_repr]
  change ⟪(heatCoefficient (rate i) t : 𝕜) • b.repr x i, b.repr y i⟫_𝕜 =
    ⟪b.repr x i, (heatCoefficient (rate i) t : 𝕜) • b.repr y i⟫_𝕜
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, mul_comm]

theorem spectralHeat_energy (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) (x : E) :
    HasSum (fun i => heatCoefficient (rate i) t * ‖b.repr x i‖^2)
      (RCLike.re ⟪spectralHeat b rate hrate t x, x⟫_𝕜) := by
  have h := (lp.hasSum_inner (b.repr (spectralHeat b rate hrate t x)) (b.repr x)).mapL
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  rw [b.repr.inner_map_map] at h
  convert h using 1
  ext i
  simp only [RCLike.reCLM_apply, spectralHeat_repr]
  change heatCoefficient (rate i) t * ‖b.repr x i‖^2 =
    RCLike.re ⟪(heatCoefficient (rate i) t : 𝕜) • b.repr x i, b.repr x i⟫_𝕜
  rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  exact congrArg (fun a : ℝ => heatCoefficient (rate i) t * a)
    (norm_sq_eq_re_inner (𝕜 := 𝕜) (b.repr x i))

theorem spectralHeat_nonneg (b : HilbertBasis ι 𝕜 E) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ) (x : E) :
    0 ≤ RCLike.re ⟪spectralHeat b rate hrate t x, x⟫_𝕜 := by
  rw [← (spectralHeat_energy b rate hrate t x).tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg (heatCoefficient_nonneg _ _) (sq_nonneg _))

end Generic

/-- The actual complex radial heat operators, using the literal
complexification of a real Green eigenbasis. -/
def complexRadialHeat {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ) :
    ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  spectralHeat (complexRadialBasis b) (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i))).le) t

theorem complexRadialHeat_repr {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ)
    (f : ComplexRadialL2) (i : ι) :
    (complexRadialBasis b).repr (complexRadialHeat hc b e he t f) i =
      (heatCoefficient (e i)⁻¹ t : ℂ) * (complexRadialBasis b).repr f i :=
  spectralHeat_repr (complexRadialBasis b) (fun i => (e i)⁻¹) _ t f i

theorem complexRadialHeat_on_mode {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    complexRadialHeat hc b e he t (complexEmbed (b i)) =
      (Real.exp (-(t*(e i)⁻¹)) : ℂ) • complexEmbed (b i) := by
  simpa only [complexRadialBasis_apply] using
    spectralHeat_on_basis (complexRadialBasis b) (fun i => (e i)⁻¹)
      (fun i => (inv_pos.mpr (greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i))).le)
      ht i

theorem complexRadialHeat_injective {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (t : ℝ) :
    Function.Injective (complexRadialHeat hc b e he t) :=
  spectralHeat_injective (complexRadialBasis b) (fun i => (e i)⁻¹) _ t

end UV.ExpandedRadialOperator
