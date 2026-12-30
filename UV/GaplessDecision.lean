import UV.GaplessExponential

/-! Equivalent finite tests at fixed positive depth. They require no varying spectral basis or positive spectral gap. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



open Asymptotics
variable {A L : ℝ → MatrixC ι} {Q : MatrixC ι} {t M : ℝ} {y : ι → ℝ}

theorem transfer_iff_corner
    (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (hy : ∀ i, 0 ≤ y i) (hd : A t=diag y) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun z => heat (shift M (A z)) r) t ↔
      (fun h => kernelProjection y * A (t+h) * kernelProjection y) =o[𝓝 0] (fun h : ℝ => h) := by
  have hf := (hl.add_const (M^2 • (1 : MatrixC ι))).congr_of_eventuallyEq
    (show (fun u => A u * A u) =ᶠ[𝓝 t] _ from hs)
  exact (transfer_iff_root (square_continuity hf.continuousAt hc) hd hr M).trans
    (root_iff_corner hl hs hc hy hd)

theorem corner_suffices
    (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1 : MatrixC ι))
    (hc : ∀ᶠ z in 𝓝 t, SpectralLower (A z) 0)
    (hy : ∀ i, 0 ≤ y i) (hd : A t=diag y)
    (hk : (fun h => kernelProjection y * A (t+h) * kernelProjection y) =o[𝓝 0] (fun h : ℝ => h))
    (r : ℝ) :
    let V := ∫ v in Ioi (0:ℝ), heat (A t) v * Q * heat (A t) v
    let P := fun t v => heat (shift M (A t)) v
    HasDerivAt A V t ∧ A t*V+V*A t = Q ∧
    IntegrableOn (sandwich (heat (A t)) Q) (Ioi 0) ∧
    HasDerivAt (fun z => P z r) (-(∫ v in (0:ℝ)..r, P t (r-v) * V * P t v)) t ∧
    (∀ i j, y i=0 → y j=0 → V i j=0 ∧ Q i j=0 ∧
      HasDerivAt (fun z => P z r i j) 0 t) := by
  have h := ((root_iff_corner hl hs hc hy hd).mpr hk).hasDerivAt
  obtain ⟨he,hi,eq,hp,hc⟩ := gapless_transfer h hl hs hc hy hd r
  dsimp only
  rw [←eq]
  exact ⟨h,he,hi,hp,hc⟩

theorem zero_depth (A : ℝ → MatrixC ι) (t M : ℝ) :
    HasDerivAt (fun z => heat (shift M (A z)) 0) 0 t := by
  simp only [heat_zero]
  exact hasDerivAt_const _ _

end UV.VariationFinish
