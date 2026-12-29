import UV.HeatBulkSpectrum

/-! All comparisons survive symmetrization pointwise on a common conull set. The weak-charge interval and the soft ball are independent of the realization and the averaging weights. -/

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
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
open ConvexLimit
namespace Density
variable {G} (W:G.Density) {p:V} (v w:V)

theorem bounds (h:W.Good p) (g:W.Good (-p)):M.Bounds p (W.K p):=by
  have d:0≤(‖p‖^2)⁻¹:=by positivity
  constructor
  · intro v w
    rw [K,symmetrize,symmetrize,W.symmetry v w h,W.symmetry v w g]
  · intro v
    have a:=W.comparison v h
    have b:=W.comparison v g
    rw [low_neg,high_neg] at b
    rw [K,symmetrize]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [a.1,b.1]) d,
      mul_le_mul_of_nonneg_left (by linarith only [a.2,b.2]) d⟩
  intro r v
  have a:=W.deficit v h r
  have b:=W.deficit v g (by rwa [norm_neg])
  rw [plane_neg] at b
  rw [K,symmetrize]
  exact mul_le_mul_of_nonneg_left (by linarith only [a,b]) d

theorem spectrum:M.Spectrum W.K:=by
  refine ⟨symm_m W.measurable,symm_linear W.D,fun p v w=>W.even v w p,?_⟩
  filter_upwards [W.good,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae W.good]
    with p h g
  exact ⟨h.1,W.bounds h g⟩

end Density

end Model.Run
end Volume
end UV.HeatBulk
