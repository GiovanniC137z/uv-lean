import UV.LocalNormalJointLimit

/-! Canonical connected matter components. Equality of the two endpoint colors on every line determines the component equivalence relation. The label type is the range, so it has no spurious empty components. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
variable {m:ℕ}
namespace Layout
variable (s t:Fin m→Fin (n+1))

open scoped Classical
def agree (i j:V):Prop:=∀ p:V→Bool,(∀ e,p (s e)=p (t e))→p i=p j
def part (i:V):Finset V:=Finset.univ.filter (agree s t i)

theorem member (i:V):i∈part s t i:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,fun _ _=>rfl⟩

def tag (i:V):V:=(part s t i).min' ⟨i,member s t i⟩

theorem represents (i:V):agree s t i (tag s t i):=
  (Finset.mem_filter.mp (Finset.min'_mem (part s t i) ⟨i,member ..⟩)).2

theorem related (i j:V):tag s t i=tag s t j ↔ agree s t i j:=by
  constructor
  · intro h p e
    rw [represents s t i p e,represents s t j p e,h]
  intro a
  have h:part s t i=part s t j:=by
    ext k
    simp only [part,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun b p e=>(a p e).symm.trans (b p e),fun b p e=>(a p e).trans (b p e)⟩
  unfold tag
  congr

def graph:Network n m ↥(Set.range (tag s t)) where
  src:=s
  dst:=t
  tag:=Set.rangeFactorization (tag s t)
  same:=fun e=>Subtype.ext ((related s t _ _).mpr (fun _ l=>l e))
  components:=fun p h=>⟨fun i=>p i.val,fun i=>(represents s t i p h).symm⟩

theorem total:Function.Surjective (graph s t).tag:=Set.rangeFactorization_surjective

end Layout
end UV.LocalNormal
