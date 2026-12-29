import UV.HeatBulkMagneticLaplace

/-! A strict finite negative reflection form in positive carrier times. Zero-time nodes are removed by continuity and a common positive translation. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

namespace Annulus
variable (A:Annulus M) {D:Law} {Y:State D Tests}
theorem fails (h:M.Describes Y K):¬Spectral.Hankel (A.lag K):=by
  intro z
  obtain ⟨μ,i,s,r⟩:=Spectral.represent z (A.lag_pos h.matrix) (A.lag_ct h.matrix)
  exact A.no_laplace μ s h r

theorem witness (h:M.Describes Y K):
    ∃ (I:Type) (_:Fintype I) (t w:I→ℝ),(∀ i,0<t i) ∧ Spectral.quad (A.lag K) t w 0<0:=by
  by_contra e
  apply A.fails h
  refine ⟨A.lag_bdd h.matrix,?_⟩
  intro I i t w p
  let f:=fun y:ℝ=>Spectral.quad (A.lag K) (fun j=>t j+y) w 0
  have b:Continuous f:=by
    have :=A.lag_ct h.matrix
    unfold f Spectral.quad
    fun_prop
  have z:0≤f 0:=by
    refine ge_of_tendsto (b.continuousWithinAt (s:=Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with y l
    exact le_of_not_gt fun u=>e ⟨I,i,_,w,fun j=>add_pos_of_nonneg_of_pos (p j) (show 0<y from l),u⟩
  simpa only [f,add_zero] using z
end Annulus

end Magnetic
end Volume
end UV.HeatBulk
