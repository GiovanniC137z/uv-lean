import UV.OpticalEndpointBundleAction
import UV.OpticalEndpointArbitraryFold

/-! Products of two measurable Hilbert–Schmidt families are measurable in operator norm. The Schur inverse can then be taken on the open set of units. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

variable {Z:Type} [MeasurableSpace Z] {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I:Type} [Countable I] (b:HilbertBasis I ℂ H)

open SlabKernel UV.ExpandedFredholm
variable [CompleteSpace H]
variable {U V:Z→H→L[ℂ]H}

theorem nuclear_meas (a:Action U) (c:Action V)
    (u:∀ z,Summable (fun i=>‖U z (b i)‖^2)) (v:∀ z,Summable (fun i=>‖V z (b i)‖^2)) :
    StronglyMeasurable (fun z=>U z*V z) := by
  let Q:=fun i z=> nuclearRankOne ((V z).adjoint (b i)) (U z (b i))
  have l:Continuous (fun p:H × H=>nuclearRankOne p.1 p.2):=by
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      ((innerSL ℂ).continuous.comp continuous_fst)).clm_apply continuous_snd
  have m (i:I):StronglyMeasurable (Q i):=
    l.comp_stronglyMeasurable (((c.adj b) (b i)).prodMk (a (b i)))
  have s:∀ f:Finset I,StronglyMeasurable (fun z=>∑ i∈f,Q i z):=
    fun f=>Finset.stronglyMeasurable_fun_sum f fun i _=>m i
  exact stronglyMeasurable_of_tendsto (atTop:Filter (Finset I)) s
    (tendsto_pi_nhds.mpr fun z=>(nuclear_product b (V z) (U z) (v z) (u z)).2)

theorem units_meas (a:StronglyMeasurable U) (v:∀ z,IsUnit (U z)) :
    StronglyMeasurable (fun z=>Ring.inverse (U z)) := by
  let R:=H→L[ℂ]H
  let W:={x:R // IsUnit x}
  let f:Z→W:=fun z=>⟨U z,v z⟩
  have m:StronglyMeasurable f:=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp a
  have e:Continuous (fun x:W=>Ring.inverse x.val):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨u,h⟩:=x.property
    have d:ContinuousAt Ring.inverse x.val:=h ▸ NormedRing.inverse_continuousAt u
    exact d.comp continuous_subtype_val.continuousAt
  exact e.comp_stronglyMeasurable m


end Magnetic

end UV.OpticalMoment
