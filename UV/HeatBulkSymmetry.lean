import UV.HeatBulkReversal
import UV.HeatBulkExact
import UV.HeatBulkFinite
import UV.HeatBulkSampled

/-! Evenness of the exact interaction under reversal of the Fourier coordinates. The mixed difference therefore determines the change from zero background. -/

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

open PhotonLimit UV.RelativeSoft.Chord Fluctuation
variable {I:Type} [Fintype I] (k:I→MeanZeroMode)

theorem zero (p:V):(finiteField hr a k 0).A p=0:=by
  have h:=finite_sub hr a k 0 0 p
  rwa [sub_self,sub_self] at h

theorem neg (X:Slots I→ℝ) (p:V):(finiteField hr a k (-X)).A p= -(finiteField hr a k X).A p:=by
  simpa only [zero_sub,zero] using finite_sub hr a k 0 X p

include hR in
theorem even (m:ℝ) (X:Slots I→ℝ):logProjected hr ha e m k (-X)=logProjected hr ha e m k X:=
  (Charge.even (neg hr k X) (period_gap hr hR) ha e m).symm

def signed {E:Type} [Neg E] [Zero E] (x:E) (s:Fluctuation.Sign):E:=match s with
  | none=>0
  | some true=>x
  | some false=> -x

def directions {Ω:Type} (Y:Ω→Slots I→ℝ) (u:Slots I→ℝ):Ω→Fluctuation.Sign→Connection (frame hr):=
  fun x s=>finiteField hr a k (signed (Y x) s+u)

theorem line_coords (X:Slots I→ℝ) (p z:V) (s:Fluctuation.Sign):
    line (finiteField hr a k (signed X s)).A p z=
      wiggle (line (finiteField hr a k X).A p z) s:=by
  cases s with
  | none=>simp [signed,wiggle,line,zero]
  | some b=>
    cases b
    · simp only [signed,wiggle,line,neg,inner_neg_right,intervalIntegral.integral_neg]
    · rfl

theorem shifted (X u:Slots I→ℝ) (p:V):
    (finiteField hr a k (X+ -u)).A p=(finiteField hr a k X).A p-(finiteField hr a k u).A p:=by
  rw [←sub_eq_add_neg,finite_sub]

end Volume
end UV.HeatBulk
