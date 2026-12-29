import UV.HeatBulkFixed

/-! The unexpanded full-box covariance has a fourth-order remainder on every finite direction. The same constant works for all directions and periods. -/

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
variable (t:Finset (ModeSlot 4)) (u:Sample)

def reading (t:Finset (ModeSlot 4)) (u:Sample):Sample→ℝ:=
  fun X=>SlabPhoton.cylinder t u (standardized X)

def jacobi (t:Finset (ModeSlot 4)) (u:Sample):=hess ha m (fixed hr a t u)

include hR
theorem uniform_four (w:weak a hm e≤1/8):
    |variance (commonGaussian 4) (exactWeight hr ha e m) (reading t u)-
      SlabPhoton.cost t u-e^2*jacobi (m:=m) hr ha t u|≤constant a hm*e^4*SlabPhoton.cost t u:=by
  have v:=(panel_limit (m:=m) hr hR ha e u t).sub_const (SlabPhoton.cost t u)
  refine le_of_tendsto (v.sub_const (e^2*jacobi (m:=m) hr ha t u)).abs ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  have h:=finite_fourth hr hR ha hm e s w (restrictedTest s t u)
  have g:=same_hess (m:=m) hr hR ha t u hs
  unfold waveAt at g
  simp_rw [restrict_power hs u,restrict_pairing hs u,g] at h
  exact h

theorem mean_zero:
    testMoment (commonGaussian 4) (exactWeight hr ha e m) (reading t u) 1=0:=by
  have i:=moments_le_two (cylinder_lp normalized_law t u)
  have d:=projected_dom hr ha e m
  have b:=projected_meas hr hR ha e m
  have p:=projected_limit hr ha hR e m
  have l:Tendsto (fun s=>testMoment (commonGaussian 4) (projectedWeight hr ha e m s) (reading t u) 1)
      atTop (𝓝 (testMoment (commonGaussian 4) (exactWeight hr ha e m) (reading t u) 1)):=by
    have a:=i 1 (by norm_num)
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x=>‖reading t u x^1‖*maxWeight ha m (frame hr))
      (Eventually.of_forall fun s=>a.aestronglyMeasurable.mul (b s)) _ (a.norm.mul_const _)
    · exact p.mono fun x hx=>tendsto_const_nhds.mul hx
    exact Eventually.of_forall fun s=>(d s).mono fun x hx=>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  apply tendsto_nhds_unique l
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  have h:=centered hr hR ha e s m (restrictedTest s t u)
  simp_rw [restrict_pairing hs u] at h
  exact h.symm

end Volume
end UV.HeatBulk
