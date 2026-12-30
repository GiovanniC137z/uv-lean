import UV.GaplessContinuity
import UV.GaplessInverse

/-! Sharp finite-dimensional threshold for a transfer derivative in the presence of a zero eigenspace. The orthogonal projection is frozen at the evaluation point. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



open Asymptotics
variable {A L : ℝ → MatrixC ι} {Q : MatrixC ι} {t M : ℝ} {y : ι → ℝ}

theorem detect_zero_derivative
    (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (hy : ∀ i, 0 ≤ y i) (hd : A t=diag y) :
    DifferentiableAt ℝ A t ↔ HasDerivAt (fun z => compression y (A z)) 0 t := by
  constructor
  · intro h
    have e : compression y (deriv A t) = 0 := by
      ext i j
      rw [compression_entry,Matrix.zero_apply]
      exact ite_eq_right_iff.mpr (fun hij => corner_zero h.hasDerivAt hc hd hij.1 hij.2)
    rw [←e]
    exact (compression y).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  intro hk
  have hf := (hl.add_const (M^2 • (1 : MatrixC ι))).congr_of_eventuallyEq
    (show (fun u => A u * A u) =ᶠ[𝓝 t] _ from hs)
  have ha := square_continuity hf.continuousAt hc
  have h1 := hasStrictFDerivAt_id (𝕜:=ℝ) (A t)
  have h2 := (h1.fun_mul' h1).add (compression y).hasStrictFDerivAt
  refine inverse_path ha h2 ?_ (hf.add hk).differentiableAt
  intro V hv
  change A t * V + V * A t + compression y V = 0 at hv
  rw [hd] at hv
  exact augmented_zero hy V hv

theorem root_iff_corner
    (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (hy : ∀ i, 0 ≤ y i) (hd : A t=diag y) :
    DifferentiableAt ℝ A t ↔
      (fun h => kernelProjection y * A (t+h) * kernelProjection y) =o[𝓝 0] (fun h : ℝ => h) := by
  have e : compression y (A t)=0 := by
    ext i j
    rw [compression_entry,Matrix.zero_apply]
    split_ifs with h
    · rw [hd,diag]
      by_cases he : i=j <;> simp [he,h.2]
    rfl
  rw [detect_zero_derivative hl hs hc hy hd,hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [e,smul_zero,sub_zero]
  rfl

end UV.VariationFinish
