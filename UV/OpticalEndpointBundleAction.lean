import UV.OpticalEndpointBundleMeasure

/-! Strong operator measurability, stable under products, adjoints and application to varying endpoints. Only the Hilbert space needs a countable basis. -/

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

def Action (U:Z→H→L[ℂ]H) := ∀ x:H, StronglyMeasurable (fun z=>U z x)

namespace Action
variable {U V:Z→H→L[ℂ]H}

theorem compose {Y:Type} [MeasurableSpace Y] (a:Action U) {g:Y→Z} (m:Measurable g) :
    Action (fun y=>U (g y)) :=
  fun x=>(a x).comp_measurable m

include b in
theorem act (a:Action U) {x:Z→H} (m:StronglyMeasurable x) :
    StronglyMeasurable (fun z=>U z (x z)) := by
  let f:=fun s:Finset I=>fun z=>∑ i∈s,⟪b i,x z⟫ • U z (b i)
  have w:∀ s,StronglyMeasurable (f s):=fun s=>Finset.stronglyMeasurable_fun_sum s fun i _=>
    (stronglyMeasurable_const.inner m).smul (a _)
  refine stronglyMeasurable_of_tendsto (atTop:Filter (Finset I)) w
    (tendsto_pi_nhds.mpr fun z=>?_)
  have l:=(b.hasSum_repr (x z)).map (U z) (U z).continuous
  simp only [Function.comp_def,b.repr_apply_apply,map_smul] at l
  exact l

theorem minus (a:Action U) : Action (fun z=> -U z) :=fun x=>(a x).neg
theorem plus (a:Action U) (c:Action V) : Action (fun z=> U z+V z) :=fun x=>(a x).add (c x)

include b in
theorem mul (a:Action U) (c:Action V) : Action (fun z=> U z*V z) :=
  fun x=>a.act b (c x)

variable [CompleteSpace H]
include b in
theorem adj (a:Action U) : Action (fun z=>(U z).adjoint) := by
  intro x
  apply from_coordinates b
  intro i
  simp_rw [ContinuousLinearMap.adjoint_inner_right]
  exact ((a (b i)).inner stronglyMeasurable_const).measurable

omit [CompleteSpace H] in
theorem strong {U:Z→H→L[ℂ]H} (a:StronglyMeasurable U) : Action U := by
  intro x
  have c:Continuous (fun T:H→L[ℂ]H=>T x):=by fun_prop
  exact c.comp_stronglyMeasurable a
end Action


end Magnetic

end UV.OpticalMoment
