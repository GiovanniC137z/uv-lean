import UV.PhotonHalfRadial
import UV.ContinueSpectrumFourier

/-! The untouched frequency measure includes both signs of the clock frequency.
There is no infrared or ultraviolet truncation of either integral. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

open UV.RevisionSpectrum

def density (L : ℝ) (p : K × ℝ) :=
  (p.2^2+‖p.1‖^2)⁻¹ * (h L ‖p.1‖^2/(2*π)^4)

theorem d_pos (L : ℝ) (p : K × ℝ) : 0 ≤ density L p := by unfold density; positivity

theorem frequency {k : K} (hk : k≠0) (L : ℝ) :
    Integrable (fun ω => density L (k,ω)) ∧ (∫ ω, density L (k,ω)) = w L ‖k‖ := by
  have hp := norm_pos_iff.mpr hk
  refine ⟨(continueCauchy_integrable hp).mul_const (h L ‖k‖^2/(2*π)^4),?_⟩
  have hi : (∫ ω : ℝ, (ω^2+‖k‖^2)⁻¹) = π/‖k‖ := by
    have h1 := continueCauchyWave_integral hp 0
    apply Complex.ofReal_injective
    rw [←integral_complex_ofReal]
    simpa [continueCauchyWave] using h1
  change (∫ ω : ℝ, (ω^2+‖k‖^2)⁻¹*(h L ‖k‖^2/(2*π)^4)) = _
  rw [integral_mul_const,hi,w]
  field_simp

theorem mass {L : ℝ} (hl : 0<L) :
    Integrable (density L) (volume.prod volume) ∧
    (∫ p, density L p ∂(volume.prod volume)) = C L := by
  have hm : Measurable (density L) := by
    unfold density
    have := (h_cont L).measurable
    fun_prop
  have hk : ∀ᵐ k : K, k≠0 := by simp [ae_iff]
  have hi : Integrable (density L) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hk.mono fun _ he => (frequency he L).1,?_⟩
    apply (finite hl).congr
    filter_upwards [hk] with k he
    simp only [Real.norm_of_nonneg (d_pos _ _),(frequency he L).2]
  refine ⟨hi,(integral_prod _ hi).trans (integral_congr_ae ?_)⟩
  filter_upwards [hk] with k he using (frequency he L).2

end UV.PhotonHalf
