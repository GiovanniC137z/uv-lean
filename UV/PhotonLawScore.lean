import UV.PhotonSewingResponse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Vary the probability density relative to the reference law and the physical
readout in the same derivative. The covariance numerator is fixed. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped ComplexInnerProductSpace Topology
namespace UV.PhotonSewing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def free (d : ℝ → ℝ) (C : H →L[ℂ] H) (u : ℝ → H) (t : ℝ) :=
  d t * (inner ℂ (u t) (C (u t))).re

theorem score (d : ℝ → ℝ) (C : H →L[ℂ] H) (u : ℝ → H) (w v : H) (s : ℝ)
    (hc : C.adjoint=C) (hw : (inner ℂ (u 0) (C (u 0))).re=‖w‖^2)
    (hd : d 0=1) (hs : HasDerivAt d s 0) (hu : HasDerivAt u v 0) :
    HasDerivAt (free d C u) (s*‖w‖^2+2*(inner ℂ v (C (u 0))).re) 0 := by
  have hv := (C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hu
  have he := hu.inner ℂ hv
  have hi := hs.mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) he)
  have hr : (inner ℂ (u 0) (C v)).re=(inner ℂ v (C (u 0))).re := by
    rw [← C.adjoint_inner_left,hc,←inner_conj_symm]
    rfl
  convert hi using 1
  change _ = s * (inner ℂ (u 0) (C (u 0))).re + d 0 *
    (inner ℂ (u 0) (C v) + inner ℂ v (C (u 0))).re
  rw [hw,hd,Complex.add_re,hr]
  ring

theorem averaged_score (d : Ω → ℝ → ℝ) (C : Ω → H →L[ℂ] H) (u : Ω → ℝ → H)
    (w v : Ω → H) (s : Ω → ℝ)
    (h : ∀ᵐ ξ ∂μ,(C ξ).adjoint=C ξ ∧
      (inner ℂ (u ξ 0) (C ξ (u ξ 0))).re=‖w ξ‖^2 ∧ d ξ 0=1 ∧
      HasDerivAt (d ξ) (s ξ) 0 ∧ HasDerivAt (u ξ) (v ξ) 0)
    (hdiff : HasDerivAt (fun t => ∫ ξ, free (d ξ) (C ξ) (u ξ) t ∂μ)
      (∫ ξ, deriv (free (d ξ) (C ξ) (u ξ)) 0 ∂μ) 0) :
    HasDerivAt (fun t => ∫ ξ, free (d ξ) (C ξ) (u ξ) t ∂μ)
      (∫ ξ, s ξ*‖w ξ‖^2+2*(inner ℂ (v ξ) (C ξ (u ξ 0))).re ∂μ) 0 := by
  convert hdiff using 1
  apply integral_congr_ae
  filter_upwards [h] with ξ hx
  obtain ⟨hc,hw,hd,hs,hu⟩ := hx
  exact (score _ _ _ _ _ _ hc hw hd hs hu).deriv.symm

end UV.PhotonSewing
