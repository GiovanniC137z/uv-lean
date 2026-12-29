import UV.HeatBulkSourceRoot

/-! Pull the sharp capped bound back to the common Maxwell probability space. The cutoff in the observation and the cutoff in the weight use the same slots. -/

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

open PhotonLimit
open scoped Classical
variable (u:Input)

include hR
theorem cut_exp (w:weak a hm e<1) (d:Finset Key) (t:ℝ) (j:ℕ):
    (∫ x,capped t j (sectionAt u d x)*projectedWeight hr ha e m (cutset d) x ∂commonGaussian 4)≤
      priceTilt t (weak a hm e) (SlabPhoton.cost d u)*
        (∫ x,projectedWeight hr ha e m (cutset d) x ∂commonGaussian 4):=by
  let s:=cutset d
  let k:=fun i:s=>i.val
  let f:=logProjected hr ha e m k
  let v:=restrictedTest s d u
  have c:Continuous f:=projected_cont hr hR ha e k m
  have b:=finite_exp c (ceiling (m:=m) hr ha e _) (even hr hR ha e k m) w
    (projected_second hr hR ha hm e k Subtype.val_injective) v t j
  have g:Continuous (fun x=>capped t j (pairing v x)*exp (f x)):=
    ((capped_cont t j).comp (by unfold pairing;fun_prop)).mul c.rexp
  have r:=cut_law s
  rw [←r.map_eq,integral_map r.measurable.aemeasurable g.aestronglyMeasurable,
    integral_map r.measurable.aemeasurable c.rexp.aestronglyMeasurable] at b
  have z:d.image Prod.fst⊆s:=Finset.Subset.refl _
  simp only [v,restrict_pairing z u,restrict_power z u,f,k,←exponential] at b
  refine le_trans (le_of_eq ?_) b
  apply integral_congr_ae
  filter_upwards [partial_ae normalized_law u d] with x a
  rw [sectionAt,a]

end Volume
end UV.HeatBulk
