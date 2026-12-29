import UV.PhotonLimitSide

/-! Extend the two law identities to the closed subspaces by continuity. Every reflected family shares the same reflection point. -/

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
namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

theorem moved_char (h:Event) {u v:Input} (b:(u,v)∈S.moved h):D.char v=D.char u:=by
  have a:IsClosed {z:Input×Input|D.char z.2=D.char z.1}:=
    isClosed_eq (D.char_cont.comp continuous_snd) (D.char_cont.comp continuous_fst)
  have r : (u,v)∈closure (S.shifted h:Set (Input×Input)):=b
  change (u,v)∈{z:Input×Input|D.char z.2=D.char z.1}
  refine closure_minimal ?_ a r
  rintro z ⟨f,loc,c,e⟩
  change D.char z.2=D.char z.1
  rw [←e,←c,D.space,D.time loc]

theorem reflected_char {I:Type} [Fintype I] (u v:I→Input) (b:∀ i,(u i,v i)∈S.reflected):
    Good (fun i j=>D.char (u i-v j)):=by
  choose x a d using fun i=>mem_closure_iff_seq_limit.mp
    (show (u i,v i)∈closure (S.mirror:Set (Input×Input)) from b i)
  refine Good.limit (l:=atTop) (K:=fun n i j=>D.char ((x i n).1-(x j n).2)) ?_ ?_
  · intro n
    choose F r s using fun i=>
      (show S.Paired (x i n).1 (x i n).2 from a i n)
    simpa only [Face.diff,r,s] using D.reflect F
  intro i j
  exact (D.char_cont.tendsto _).comp ((d i).fst_nhds.sub (d j).snd_nhds)

end TimeLimit
end Cell
end UV.PhotonLimit
