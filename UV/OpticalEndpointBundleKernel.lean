import UV.OpticalEndpointBundleAction
import UV.OpticalEndpointArbitraryStep

/-! A jointly measurable kernel acts measurably on the full Hilbert space. The spatial estimates do not require norm measurability of individual inverse kernels. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open SlabKernel
variable {Z X:Type} [MeasurableSpace Z] [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] {I:Type} [Countable I] (b:HilbertBasis I ℂ (Lp ℂ 2 μ))

include b in
theorem kernel_act (U:Z→Bounded X)
    (a:Measurable (fun p:(Z × X) × X=>(U p.1.1).val p.1.2 p.2)) :
    Action (fun z=>operator μ (U z)) := by
  intro x
  apply from_coordinates b
  intro i
  let f:=fun q:Z × X=>∫ t,(U q.1).val q.2 t*x t ∂μ
  have mf:Measurable f:=(a.mul ((Lp.stronglyMeasurable x).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have h (z:Z):⟪b i,operator μ (U z) x⟫=∫ t,f (z,t)*conj (b i t) ∂μ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [operator_coe μ (U z) x] with t ht
    rw [RCLike.inner_apply,ht]
  simp_rw [h]
  exact (mf.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable


end Magnetic

end UV.OpticalMoment
