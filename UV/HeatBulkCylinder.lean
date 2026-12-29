import UV.HeatBulkCompare

/-! The anisotropic bounds persist for the exact unprojected determinant on arbitrary cylinders. Removing Gaussian coordinates does not remove the measured source. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)


open scoped Classical
def rate (a R:ℝ) (hm:0<m) (e:ℝ) (u:Sample) (i:ModeSlot 4) (b:Bool):=
  u i^2/(if b then 1+δmode a R hm e i.1 else 1-δmode a R hm e i.1)

theorem match_sum (u:Sample) {t:Finset (ModeSlot 4)} {s:Finset MeanZeroMode}
    (l:t.image Prod.fst⊆s) (b:Bool):
    dual ((if b then upperPrice else lowerPrice) (penalty a R hm e (fun i:s=>i.val)))
      (restrictedTest s t u)=(∑ i∈t,rate a R hm e u i b):=by
  cases b <;>
    simp [dual,lowerPrice,upperPrice,
      restrictedTest,ite_div]
  · exact through_slots l (fun i=>rate a R hm e u i false)
  exact through_slots l (fun i=>rate a R hm e u i true)

include hR
theorem cylinder_bounds (p:weak a hm e<1) (u:Sample) (t:Finset (ModeSlot 4)):
    let v:=variance (commonGaussian 4) (exactWeight hr ha e m)
      (fun X=>SlabPhoton.cylinder t u (standardized X))
    (∑ i∈t,rate a R hm e u i true)≤v ∧ v≤∑ i∈t,rate a R hm e u i false:=by
  have h:=panel_limit (m:=m) hr hR ha e u t
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
    rw [←match_sum hm e u hs]
    have a:=(projected hr hR ha hm e p s (restrictedTest s t u)).1
    simp_rw [restrict_pairing hs u] at a
    exact a
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  rw [←match_sum hm e u hs]
  have a:=(projected hr hR ha hm e p s (restrictedTest s t u)).2
  simp_rw [restrict_pairing hs u] at a
  exact a

end Volume
end UV.HeatBulk
