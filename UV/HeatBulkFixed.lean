import UV.HeatBulkFourth

/-! A fixed polarized source is literally the same field in every larger Maxwell projection. Its unit-charge Hessian is unchanged. -/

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

def waveAt (hr:0<R) (a:ℝ) (s:Finset MeanZeroMode) (t:Finset (ModeSlot 4)) (u:Sample):=
  finiteField hr a (fun i:s=>i.val) (restrictedTest s t u)
def fixed (hr:0<R) (a:ℝ) (t:Finset (ModeSlot 4)) (u:Sample):=
  waveAt hr a (t.image Prod.fst) t u
def feature (t:Finset (ModeSlot 4)) (u:Sample) (k:MeanZeroMode):V:=
  WithLp.toLp 2 fun j=>if (k,0,j)∈t then u (k,0,j) else 0

theorem series_at (s:Finset MeanZeroMode) (x:V):
    (waveAt hr a s t u).A x=∑ i∈s,shape R i x • loadMode hr a i (feature t u i):=
  Finset.sum_attach s (fun i=>shape R i x • loadMode hr a i (feature t u i))

theorem field_eq {s:Finset MeanZeroMode} (l:t.image Prod.fst⊆s) (x:V):
    (waveAt hr a s t u).A x=(fixed hr a t u).A x:=by
  rw [fixed,series_at,series_at]
  symm
  apply Finset.sum_subset l
  intro i _ h
  have v:feature t u i=0:=by
    ext j
    exact if_neg fun r=>h (Finset.mem_image_of_mem Prod.fst r)
  rw [v,loadMode,map_zero,smul_zero,smul_zero]

include hR in
theorem same_hess {s:Finset MeanZeroMode} (l:t.image Prod.fst⊆s):
    hess ha m (waveAt hr a s t u)=hess ha m (fixed hr a t u):=by
  have e (f:ℝ):logAt ha f m (waveAt hr a s t u)=logAt ha f m (fixed hr a t u):=by
    apply Charge.move (d:=0) (period_gap hr hR)
    intro p
    rw [add_zero,field_eq hr t u l]
  unfold hess
  rw [funext e]

end Volume
end UV.HeatBulk
