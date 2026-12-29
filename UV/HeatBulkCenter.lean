import UV.HeatBulkDensity

/-! Every square-summable reading of the exact law has mean zero and squared norm equal to the physical connected variance. No stationarity or reflection hypothesis is used. -/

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

def cutset (t:Finset Key):=t.image Prod.fst
theorem cofinal:Tendsto cutset atTop atTop:=by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.image fun k=>(k,(0:Fin 2),(0:Fin 4)))] with t ht
  exact fun i hi=>Finset.mem_image.mpr ⟨(i,0,0),ht (Finset.mem_image_of_mem _ hi),rfl⟩

def sectionAt (u:Input) (t:Finset Key):=∑ i∈t,summand normalized_law u i

theorem exhaust:Tendsto (sectionAt u) atTop (𝓝 (isonormal normalized_law u)):=
  (summand_summable normalized_law u (slot_sum u).summable).hasSum

theorem to_density:
    ∀ᵐ x ∂commonGaussian 4,Tendsto (fun t=>projectedWeight hr ha e m (cutset t) x)
      atTop (𝓝 ((density hr hR ha m e).f x)):=by
  filter_upwards [projected_limit hr ha hR e m,density_eq (m:=m) hr hR ha e] with x p d
  rw [←d];exact p.comp cofinal

theorem zero_mean:
    (density hr hR ha m e).law.mean (photon hr hR ha m e u)=0:=by
  let A:=density hr hR ha m e
  have l:=PhotonLimit.first_limit (fun t=>projected_meas hr hR ha e m (cutset t))
    (fun t=>projected_dom hr ha e m (cutset t)) (to_density hr hR ha e) (exhaust u)
  change A.law.mean (A.test (isonormal normalized_law u))=0
  rw [A.expect]
  suffices testMoment (commonGaussian 4) A.f (isonormal normalized_law u) 1=0 by rw [this,zero_div]
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun t=>?_ )
  have b:=centered hr hR ha e (cutset t) m (restrictedTest (cutset t) t u)
  simp_rw [restrict_pairing (s:=cutset t) (t:=t) (Finset.Subset.refl _) u] at b
  rw [←b]
  exact integral_congr_ae ((partial_ae normalized_law u t).symm.mono fun _ a=>by simp only [a,sectionAt])

theorem measured:‖photon hr hR ha m e u‖^2=observed hr ha m e u:=by
  have l:=(density hr hR ha m e).connected (isonormal normalized_law u)
  change ‖photon hr hR ha m e u‖^2-(density hr hR ha m e).law.mean (photon hr hR ha m e u)^2=_ at l
  rw [zero_mean,zero_pow (by decide:2≠0),sub_zero] at l
  simp only [variance,moment_eq] at l
  exact l

end Volume
end UV.HeatBulk
