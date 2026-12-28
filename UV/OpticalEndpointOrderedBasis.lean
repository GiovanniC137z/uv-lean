import UV.OpticalEndpointOrderedSignal

/-! Separability of the noise space and real linearity of the Gaussian variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

open UV.SlabPhoton UV.SlabPhoton.Vacuum Model

theorem real_basis_countable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {I : Type*} (b : HilbertBasis I ℝ H) : Countable I := by
  classical
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/3:ℝ)) (Metric.ball (b j) (1/3:ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := norm_inner_le_norm (𝕜 := ℝ) (b i) (b i-b j)
    simp [inner_sub_right, orthonormal_iff_ite.mp b.orthonormal, hij, b.orthonormal.norm_eq_one] at h
    linarith
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))

theorem has_noise_basis : ∃ I:Type,Countable I ∧ Nonempty (HilbertBasis I ℝ NoiseSpace) := by
  obtain ⟨S,b,_⟩:=exists_hilbertBasis ℝ NoiseSpace
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace.CountablyGenerated Model.Signal := by infer_instance
  letI : IsSeparable spectrumLaw := isSeparable_of_sigmaFinite _
  exact ⟨S,real_basis_countable b,⟨b⟩⟩

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I:Type} (b:HilbertBasis I ℝ H)
theorem field_zero : fieldVar b 0=0 := by
  have a:=field_linear b 0 0 1
  rw [one_smul,zero_add,one_smul] at a
  exact (left_eq_add.mp a)

theorem field_minus (v:H) : fieldVar b (-v)= -fieldVar b v := by
  simpa only [neg_one_smul,add_zero,field_zero] using field_linear b v 0 (-1)

theorem field_sum {ι:Type} (s:Finset ι) (c:ι→ℝ) (v:ι→H) :
    fieldVar b (∑ i∈s,c i • v i)=∑ i∈s,c i • fieldVar b (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,field_zero]
  | @insert i s h ih=>rw [Finset.sum_insert h,Finset.sum_insert h,field_linear,ih]

end SlabOrder

end UV.OpticalMoment
