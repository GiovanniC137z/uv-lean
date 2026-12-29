import UV.HeatBulkBlockLimits
import UV.HeatBulkPairing

/-! The cell errors disappear under the same positive averaging weights that represent the sixteen matrix entries. This permits arbitrary pairs of Schwartz tests. -/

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
variable (F H:Tests)

theorem coordinate_limit (h:W.Good p) (j:SlotPair):
    Tendsto (fun n=>(W.mix n).avg (fun i=>
      testPrice F H (Lattice.snap (t i).R p) j * M.table (t i) p j)) atTop
        (𝓝 (testPrice F H p j*W.D p j)):=by
  let f:=fun i=>M.table (t i) p j
  let b:=fun i=>testPrice F H (Lattice.snap (t i).R p) j
  let a:=testPrice F H p j
  have l:Tendsto b atTop (𝓝 a):=
    (price_ct F H j h.1).tendsto.comp ((Lattice.snap_limit p).comp G.large)
  have x:Tendsto (fun i=>(b i-a)*f i) atTop (𝓝 0):=by
    rw [tendsto_iff_dist_tendsto_zero]
    have d:=((l.sub_const a).abs.mul_const (slope M.δ*slope M.δ))
    rw [sub_self,abs_zero,zero_mul] at d
    refine squeeze_zero (fun _=>dist_nonneg) (fun i=>?_) d
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (M.table_abs ..) (abs_nonneg _)
  have y:=(avg_limit W.late W.mix x).add ((h.2 j).const_mul a)
  rw [zero_add] at y
  refine y.congr fun n=>?_
  change (W.mix n).avg (fun i=>(b i-a)*f i)+a*(W.mix n).avg f=
    (W.mix n).avg (fun i=>b i*f i)
  simp only [sub_mul,Blend.diff,Blend.lin,sub_add_cancel]

theorem combine_limit (h:W.Good p):
    Tendsto (fun n=>(W.mix n).avg (fun i=>
      combine F H (Lattice.snap (t i).R p) (M.table (t i) p))) atTop
        (𝓝 (combine F H p (W.D p))):=by
  simp only [combine,Blend.sum]
  exact tendsto_finset_sum _ fun i _=>tendsto_finset_sum _ fun j _=>
    W.coordinate_limit F H h (i,j)

end Density

end Model.Run
end Volume
end UV.HeatBulk
