import UV.HeatBulkSelectDensity
import UV.HeatBulkTrackMode

/-! At an admissible momentum the convex limit is the limit of genuine finite-volume covariance blocks along a moving wave vector. Thus symmetry survives as well. -/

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

theorem mode_limit (h:W.Good p) {k:ℕ→MeanZeroMode}
    (c:∀ᶠ i in atTop,(k i).val=Lattice.key (t i).R p):
    Tendsto (fun n=>(W.mix n).avg (fun i=>M.gram (t i) (k i) v w)) atTop
      (𝓝 (contract (W.D p) v w)):=by
  obtain ⟨m,b⟩:=eventually_atTop.mp c
  refine (W.approach h v w).congr' ?_
  filter_upwards [W.late.eventually (eventually_ge_atTop m)] with n e
  rw [Blend.scalar,Blend.scalar]
  refine Finset.sum_congr rfl fun j _=>?_
  let i:=(W.mix n).i j
  rw [table_read (M:=M) (k i) _ (b i (e.trans ((W.mix n).late j))),M.contracted]

theorem symmetry (h:W.Good p):contract (W.D p) v w=contract (W.D p) w v:=by
  obtain ⟨k,_,c⟩:=G.following h.1
  exact tendsto_nhds_unique
    ((W.mode_limit v w h c).congr fun n=>congrArg (W.mix n).avg
      (funext fun i=>M.gram_symm (t i) (k i) v w)) (W.mode_limit w v h c)

end Density

end Model.Run
end Volume
end UV.HeatBulk
