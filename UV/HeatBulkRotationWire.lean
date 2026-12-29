import UV.HeatBulkWireBound
import UV.HeatBulkRotationPhi

/-! Orthogonality on the actual weighted Hilbert space. Each real detector and its opposite signed frequency transform as a single pair. -/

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
open scoped Classical
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

variable (k l:MeanZeroMode) (v w:V)

def swap (k:MeanZeroMode) (v:V):Input:=
  A.c k • wire k v + A.s k • wire (mate k) v

theorem adj_wire (i:Key):A.swap k v i=A.adj.act (wire k v) i:=by
  have t:mate i.1=k ↔ i.1=mate k:=⟨fun h=>by rw [←h,twin],fun h=>by rw [h,twin]⟩
  simp only [swap,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    act,adj,wire_read,flip,t]
  congr 1
  · split
    next a=>rw [a.1]
    simp
  · split
    next a=>rw [a.1,twin]
    simp

variable (p:A.Preserves hr ha e m)
include hR p
local notation "X" => readingMode hr hR ha m e

theorem row:
    Lp.compMeasurePreserving A.act (A.tilted hr hR ha e p) (X k v)=
      A.c k • X k v + A.s k • X (mate k) v:=by
  have h:=A.intertwine hr hR ha e p _ _ (A.adj_wire k v)
  rw [swap,map_add,map_smul,map_smul] at h
  exact h.symm

theorem pair:
    ⟪A.c k • X k v + A.s k • X (mate k) v,A.c l • X l w + A.s l • X (mate l) w⟫=
      ⟪X k v,X l w⟫:=by
  rw [←A.row hr hR ha e _ _ p,←A.row hr hR ha e _ _ p]
  exact (Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=2) ℝ A.act (A.tilted hr hR ha e p)).inner_map_map (X k v) (X l w)

end Action
end Volume
end UV.HeatBulk
