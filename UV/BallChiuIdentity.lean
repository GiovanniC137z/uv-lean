import UV.KernelRayRefinements
import Mathlib.Analysis.Calculus.DSlope

/-! The complete Ball--Chiu divided-difference vertex and its Ward
contraction. The equal-invariant value is the actual derivative, and its
one-variable limit is derived from differentiability. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace

namespace UV

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A]

def ballChiuInverse (slash : E →ₗ[ℝ] A) (Ac Bc : ℝ → ℂ) (p : E) : A :=
  (Complex.I * Ac (‖p‖ ^ 2)) • slash p + Bc (‖p‖ ^ 2) • (1 : A)

def ballChiuContract (slash : E →ₗ[ℝ] A) (Ac Bc : ℝ → ℂ) (p' p v : E) : A :=
  (Complex.I * ((Ac (‖p'‖ ^ 2) + Ac (‖p‖ ^ 2)) / 2)) • slash v +
    (⟪p' + p, v⟫_ℝ : ℂ) •
      ((Complex.I / 2 * dslope Ac (‖p‖ ^ 2) (‖p'‖ ^ 2)) • (slash p' + slash p) +
        dslope Bc (‖p‖ ^ 2) (‖p'‖ ^ 2) • (1 : A))

theorem ballChiu_contraction_ward (slash : E →ₗ[ℝ] A) (Ac Bc : ℝ → ℂ) (p' p : E) :
    ballChiuContract slash Ac Bc p' p (p' - p) =
      ballChiuInverse slash Ac Bc p' - ballChiuInverse slash Ac Bc p := by
  have hinn : ⟪p' + p, p' - p⟫_ℝ = ‖p'‖ ^ 2 - ‖p‖ ^ 2 := by
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm p p']
    ring
  have hA : ((‖p'‖ ^ 2 - ‖p‖ ^ 2 : ℝ) : ℂ) *
      dslope Ac (‖p‖ ^ 2) (‖p'‖ ^ 2) = Ac (‖p'‖ ^ 2) - Ac (‖p‖ ^ 2) := by
    simpa only [Complex.real_smul] using sub_smul_dslope Ac (‖p‖ ^ 2) (‖p'‖ ^ 2)
  have hB : ((‖p'‖ ^ 2 - ‖p‖ ^ 2 : ℝ) : ℂ) *
      dslope Bc (‖p‖ ^ 2) (‖p'‖ ^ 2) = Bc (‖p'‖ ^ 2) - Bc (‖p‖ ^ 2) := by
    simpa only [Complex.real_smul] using sub_smul_dslope Bc (‖p‖ ^ 2) (‖p'‖ ^ 2)
  unfold ballChiuContract ballChiuInverse
  rw [hinn, map_sub, smul_add, smul_smul, smul_smul]
  rw [show ((‖p'‖ ^ 2 - ‖p‖ ^ 2 : ℝ) : ℂ) *
      (Complex.I / 2 * dslope Ac (‖p‖ ^ 2) (‖p'‖ ^ 2)) =
      Complex.I / 2 * (Ac (‖p'‖ ^ 2) - Ac (‖p‖ ^ 2)) by
        rw [mul_left_comm, hA], hB]
  module

theorem ballChiu_diagonal (slash : E →ₗ[ℝ] A) (Ac Bc : ℝ → ℂ) (p v : E) :
    ballChiuContract slash Ac Bc p p v =
      (Complex.I * Ac (‖p‖ ^ 2)) • slash v +
        (2 * (⟪p, v⟫_ℝ : ℂ)) •
          ((Complex.I * deriv Ac (‖p‖ ^ 2)) • slash p + deriv Bc (‖p‖ ^ 2) • (1 : A)) := by
  unfold ballChiuContract
  simp only [dslope_same, inner_add_left, Complex.ofReal_add]
  module

/-- Derivatives supply exactly the limit of the displayed quotient at
equal invariants. This does not assume that every differentiable function
has a jointly continuous derivative. -/
theorem ballChiu_equal_invariant_limit {f : ℝ → ℂ} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) :
    Tendsto (fun v : ℝ => (f v - f u) / ((v - u : ℝ) : ℂ))
      (𝓝[≠] u) (𝓝 (deriv f u)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  convert h using 1
  funext v
  simp only [slope_def_module, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem ballChiu_origin (slash : E →ₗ[ℝ] A) (Ac Bc : ℝ → ℂ) (hA : Ac 0 = 1) (v : E) :
    ballChiuContract slash Ac Bc 0 0 v = Complex.I • slash v := by
  simp [ballChiuContract, hA]

end UV
