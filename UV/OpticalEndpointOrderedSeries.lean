import UV.OpticalEndpointOrderedBand

/-! Exchange an absolutely summable uniformly dominated mode expansion for a finite measure integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace SlabOrder

variable {X:Type} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
theorem integrated_series {v:Site→ℝ} (h:Summable v) {f:Site→X→ℂ}
    (m:∀ k,Measurable (f k)) (b:∀ k x,‖f k x‖≤v k) {g:X→ℂ}
    (e:∀ᵐ x ∂μ,HasSum (fun k=>f k x) (g x)) :
    HasSum (fun k=>∫ x,f k x ∂μ) (∫ x,g x ∂μ) := by
  have i (k:Site):Integrable (f k) μ:=Integrable.of_bound
    (m k).aestronglyMeasurable (v k) (ae_of_all _ (b k))
  have j:Summable (fun k=>∫ x,‖f k x‖ ∂μ) :=
    (h.mul_right (μ.real univ)).of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
      (fun k=>by
        have a:=integral_mono (i k).norm (integrable_const (μ:=μ) (v k)) (b k)
        rwa [integral_const,smul_eq_mul,mul_comm (μ.real univ)] at a)
  convert hasSum_integral_of_summable_integral_norm i j using 1
  exact integral_congr_ae (e.mono fun _ h=>h.tsum_eq.symm)

end SlabOrder

end UV.OpticalMoment
