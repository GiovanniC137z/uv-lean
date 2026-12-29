import UV.OpticalEndpointBundleConeSum

/-! A common measurable one-sided price suffices to pass reflection positivity through strongly converging projections. Its global expectation need not be finite. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Magnetic
variable {F G:M.History→ℂ} {f:M.half.History→ℂ} {A:M.half.History→ℝ}

theorem refl_limit {I:Type} [Countable I] (U:Finset I→M.History→ℂ)
    (h:∀ i,M.reflGood (U i)) (a:∀ i,M.halfPrice (U i) A)
    (z:∀ q,Tendsto (fun i=>U i q) atTop (𝓝 (F q))) : M.reflGood F := by
  apply M.refl_local (A:=A) (measurable_of_tendsto_metrizable' atTop (fun i=>(h i).1)
    (tendsto_pi_nhds.mpr z)) (a ∅).1
  intro g d N b
  have j (i:Finset I): Integrable (M.tested g (U i)) M.geometry:=
    Integrable.of_bound (M.tested_m d (h i).1).aestronglyMeasurable (N^2)
      (ae_of_all _ (M.test_bound (a i) b))
  apply positive_closure (l:=(atTop:Filter (Finset I))) (fun i=>(h i).2 g d (j i))
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>N^2)
  · exact .of_forall fun i=>(j i).aestronglyMeasurable
  · exact .of_forall fun i=>ae_of_all _ (M.test_bound (a i) b)
  · exact integrable_const _
  exact ae_of_all _ fun q=>tendsto_const_nhds.mul (z q)

end Model

end UV.OpticalMoment
