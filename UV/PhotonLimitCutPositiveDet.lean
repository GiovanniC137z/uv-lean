import UV.PhotonLimitCutRelay

/-! Unequal neutral slabs form a positive matrix. Only the mass and time fields of the auxiliary model enter the directed propagators. -/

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
variable {I:Type} (u:I→ℝ) (A:I→I→Background R)
  (b:∀ i,0≤u i) (a:Aligned u A) (M:Model false)

def frame {m H:ℝ} (hm:0<m) (hH:0<H):Model false where
  E:=Exponents.moving 0 (.inl rfl)
  m:=m
  g:=0
  T:=2*H
  κ:=1
  a:=1
  δ _:=1
  d:=1
  hm:=hm
  ht:=by positivity
  hk:=zero_lt_one
  ha:=zero_lt_one
  hd:=zero_lt_one
  gap _:=le_rfl

include a b hr hs
theorem determinant_good [Fintype I] {m:ℝ} (hg:2*|g|<m):
    Good (fun i j=>(exp (logAt m σ g R (width (u i) (u j)) q (read R (A i j))):ℂ)):=by
  have hm:0<m:=lt_of_le_of_lt (by positivity) hg
  obtain ⟨C,hC⟩:= (finite_range u).bddAbove
  let H:=max C 1
  let M:=frame hm (show 0<H from zero_lt_one.trans_le (le_max_right ..))
  apply unscaled hr hs q g u A b a M hg
  intro i
  change u i≤2*H/2
  have e:u i≤H:=(hC (mem_range_self i)).trans (le_max_left ..)
  linarith

end Sew
end UV.PhotonLimit
