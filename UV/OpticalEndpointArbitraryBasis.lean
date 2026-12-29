import UV.OpticalEndpointArbitrarySample
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Existence of a countable complex Hilbert basis for a measurable slab with a spatial spin fibre. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength

theorem complex_basis_countable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {I : Type*} (b : HilbertBasis I ℂ H) : Countable I := by
  classical
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/3:ℝ)) (Metric.ball (b j) (1/3:ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i-b j)
    simp [inner_sub_right, orthonormal_iff_ite.mp b.orthonormal, hij, b.orthonormal.norm_eq_one] at h
    linarith
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))


variable {X:Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  (μ:Measure X) [IsFiniteMeasure μ]

theorem has_complex_basis : ∃ I:Type,Countable I ∧ Nonempty (HilbertBasis I ℂ (Lp ℂ 2 μ)) := by
  obtain ⟨S,b,_⟩:=exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsSeparable μ := isSeparable_of_sigmaFinite _
  exact ⟨S,complex_basis_countable b,⟨b⟩⟩


end AllStrength

end UV.OpticalMoment
