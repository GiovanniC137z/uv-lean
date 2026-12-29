import UV.PhotonLimitCutExact

/-! A half-slab trace consists of the spatial connection and the oriented integral of the temporal connection from the cut. It may be shared between different total slab lengths. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)

def width (u v:ℝ):ℝ:=(u+v)/2
def splitTime (u v:ℝ):ℝ:=(u-v)/2

structure Same (B E:Background R) (c f t s:ℝ):Prop where
  space:∀ x,B.field (t,x)=E.field (s,x)
  time:∀ x,(∫ v in c..t,B.scalarPart (v,x))=∫ v in f..s,E.scalarPart (v,x)

theorem Same.eq {E:Background R} {f t s:ℝ} (a:Same B E c f t s) (σ:ℝ) (x y:Spatial):
    gauge (σ:=σ) B q g c t x y=gauge (σ:=σ) E q g f s x y:=by
  have e (z:Spatial):(clock B q c).val (t,z)=(clock E q f).val (s,z):=by
    rw [clock,clock]
    dsimp only
    rw [twoBand_onsite_transport_integral B.cs,twoBand_onsite_transport_integral E.cs,a.time]
  rw [gauge,gauge,e x,e y]
  simp only [twoBandPeriodizedHop,twoBandWindingHop,twoBandSpatialWilson,a.space]

structure Aligned {I:Type} (u:I→ℝ) (A:I→I→Background R):Prop where
  left:∀ i j t,0<t→Same (A i j) (A i i) (splitTime (u i) (u j)) 0
    (splitTime (u i) (u j)-t) (-t)
  right:∀ i j t,0<t→Same (A i j) (A j j) (splitTime (u i) (u j)) 0
    (splitTime (u i) (u j)+t) (-t)

variable {I:Type} (u:I→ℝ) (A:I→I→Background R) (H:ℝ)

def pair (i j:I):AllStrength.Entry Spatial:=
  switched hr hs (A i j) q g (splitTime (u i) (u j)) (width (u i) (u j))
    (H-splitTime (u i) (u j))
def single (i:I):AllStrength.Entry Spatial:=switched hr hs (A i i) q g 0 (u i) H

end Sew
end UV.PhotonLimit
