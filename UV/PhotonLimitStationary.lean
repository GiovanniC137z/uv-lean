import UV.PhotonLimitSpaceLimit
import UV.PhotonLimitAerialFace

/-! A common subsequence on all probes. Spatial translations act exactly. An arbitrary simultaneous time translation acts on the localized sources. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Sew
structure TimeLimit where
  T:ℕ→ℝ
  pos:∀ n,0≤T n
  large:Tendsto T atTop atTop
  P:Law
  A:Input→L[ℝ]P.H
  matchesAll:∀ v,Tracks (D:=fun n=>(S.W (T n)).law) (fun n=>S.photon (T n) v) (A v)

namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

def char (v:Input):=D.P.weyl (D.A v)
theorem approach (v:Input):
    Tendsto (fun n=>S.char (D.T n) v) atTop (𝓝 (D.char v)):=(D.matchesAll v).char

theorem time {f:ℝ→Input} (h:S.Local f) (t:ℝ):
    D.char (f t)=D.char (f 0):=by
  exact sub_eq_zero.mp (tendsto_nhds_unique ((D.approach _).sub (D.approach _))
    ((h.shift t).comp D.large))

theorem space (v:Input) (y:Spatial):
    D.char (S.rotateProbe y v)=D.char v:=by
  refine tendsto_nhds_unique (D.approach _) ((D.approach _).congr fun i=>?_)
  rw [normalize,normalize,translated]

theorem reflect {I:Type} [Fintype I] (F:I→Face S):
    Good (fun i j=>D.char ((F i).diff (F j) 0)):=by
  refine Good.limit (K:=fun n i j=>S.char (D.T n) ((F i).diff (F j) 0))
    (fun n=>?_) (fun i j=>D.approach _)
  have h:=S.adjusted_good (fun _:I=>D.T n) (fun _=>D.pos n) F
  simpa only [adjusted,gain_self,Complex.ofReal_one,one_mul,width,splitTime,
    sub_self,zero_div,add_self_div_two] using h

end TimeLimit

end Cell
end UV.PhotonLimit
