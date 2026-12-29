import UV.HeatBulkGramCoordinates

/-! Away from zero the cell label is eventually a genuine mean-zero mode. Its momentum and its transverse projection both converge. -/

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

variable {p:V}
include G
theorem following (z:p≠0):
    ∃ k:ℕ→MeanZeroMode,Tendsto (fun i=>momentum (t i).R (k i)) atTop (𝓝 p) ∧
      ∀ᶠ i in atTop,(k i).val=Lattice.key (t i).R p:=by
  have l:Tendsto (fun i=>Lattice.snap (t i).R p) atTop (𝓝 p):=
    (Lattice.snap_limit p).comp G.large
  have e:∀ᶠ i in atTop,Lattice.key (t i).R p≠0:=by
    filter_upwards [l.eventually (eventually_ne_nhds z)] with i hi
    intro r
    exact hi ((congrArg (Lattice.mark (t i).R) r).trans (Lattice.mark_zero _))
  obtain ⟨j,h⟩:=e.exists
  let k (i:ℕ):MeanZeroMode:=if g:Lattice.key (t i).R p≠0 then ⟨_,g⟩ else ⟨_,h⟩
  have b:∀ᶠ i in atTop,(k i).val=Lattice.key (t i).R p:=e.mono fun i v=>by simp [k,v]
  refine ⟨k,l.congr' ?_,b⟩
  filter_upwards [b] with i v
  rw [←Lattice.mark_mode,v]
  rfl
omit G in
theorem table_read (k:MeanZeroMode) (B:Box) (e:k.val=Lattice.key B.R p):
    M.table B p=M.entry B k:=by
  funext j
  rw [table,Lattice.lift,←e,Lattice.blank_mode]

end Model.Run
end Volume
end UV.HeatBulk
