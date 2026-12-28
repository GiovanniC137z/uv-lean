import UV.OpticalEndpointGapPositive

/-! Countable real-positive diagonal sums, first over angular sectors, then over columns. The absolute bound is used before any changes of summation order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

variable {ι Y:Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] {μ:Measure Y} [SFinite μ]

theorem positive_rows {f:ι × Y→ℂ} (i:Integrable f (Measure.count.prod μ))
    (h:∀ j,(0≤(∫ q,f (j,q) ∂μ).re ∧ (∫ q,f (j,q) ∂μ).im=0)) :
    0≤(∫ z,f z ∂Measure.count.prod μ).re ∧
    (∫ z,f z ∂Measure.count.prod μ).im=0 ∧
    ((∃ j,0<(∫ q,f (j,q) ∂μ).re) → 0<(∫ z,f z ∂Measure.count.prod μ).re) := by
  let a (j:ι) := ∫ q,f (j,q) ∂μ
  have g:Integrable a Measure.count:=i.integral_prod_left
  have s : HasSum a (∫ z,f z ∂Measure.count.prod μ) := by
    have e:(∫ z,f z ∂Measure.count.prod μ)=∑' j,a j := by
      rw [integral_prod _ i,integral_countable' i.integral_prod_left]
      simp only [count_real_singleton,one_smul,a]
    rw [e];exact (integrable_count_iff.mp g).of_norm.hasSum
  have r:=Complex.hasSum_re s
  have z:=Complex.hasSum_im s
  rw [←r.tsum_eq]
  refine ⟨tsum_nonneg (fun j=>(h j).1),z.unique ?_,?_⟩
  · rw [show (fun j=>(a j).im)=(fun _=>0) from funext fun j=>(h j).2]
    exact hasSum_zero
  · rintro ⟨j,b⟩
    exact r.summable.tsum_pos (fun k=>(h k).1) j b

end Gap

end UV.OpticalMoment
