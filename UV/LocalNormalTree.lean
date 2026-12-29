import UV.MagneticConversionClusterAnchor
import UV.GlobalConvergence

/-! For each rooted connected finite graph choose a parent of smaller rank at every other vertex. No finiteness of the spatial volume is used. -/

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

def Crosses (R:V→V→Prop):Prop:=
  ∀ s:Finset V,0∈s→s≠Finset.univ→∃ i,i∉s ∧ ∃ j∈s,R i j

def Grown (R:V→V→Prop) (s:Finset V):Prop:=
  0∈s ∧ ∃ r:V→ℕ,(∀ i∈s,r i≤s.card) ∧
    ∀ i∈s,i≠0→∃ j∈s,r j<r i ∧ R i j

theorem grow {R:V→V→Prop} {s:Finset V} (h:Grown R s)
    {i j:V} (hi:i∉s) (hj:j∈s) (e:R i j):Grown R (insert i s):=by
  obtain ⟨o,r,b,z⟩:=h
  let v:=fun k:V=>if k=i then s.card+1 else r k
  have d (k:V) (a:k∈s):v k=r k:=if_neg (show k≠i from fun q=>hi (q ▸ a))
  refine ⟨Finset.mem_insert_of_mem o,v,?_,?_⟩
  · intro k hk
    rw [Finset.card_insert_of_notMem hi]
    rcases Finset.mem_insert.mp hk with rfl|a
    · simp [v]
    rw [d _ a]
    exact (b k a).trans (Nat.le_succ _)
  intro k hk w
  rcases Finset.mem_insert.mp hk with u|a
  · subst k
    refine ⟨j,Finset.mem_insert_of_mem hj,?_,e⟩
    rw [d j hj]
    simpa [v] using Nat.lt_succ_of_le (b j hj)
  obtain ⟨l,hl,p,q⟩:=z k a w
  exact ⟨l,Finset.mem_insert_of_mem hl,by rw [d k a,d l hl];exact p,q⟩

theorem parent {R:V→V→Prop} (h:Crosses R):
    ∃ (p:Fin n→V) (r:V→ℕ),∀ i:Fin n,r (p i)<r i.succ ∧ R i.succ (p i):=by
  classical
  let U:Finset (Finset V):=Finset.univ.filter (Grown R)
  have a:U.Nonempty:=by
    refine ⟨{0},Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,fun _=>0,?_,?_⟩⟩ <;> simp
  obtain ⟨s,v,b⟩:=U.exists_max_image Finset.card a
  have e:=(Finset.mem_filter.mp v).2
  by_cases g:s=Finset.univ
  · subst s
    obtain ⟨_,r,_,z⟩:=e
    choose p _ q using fun i:Fin n=>z i.succ (Finset.mem_univ _) (Fin.succ_ne_zero _)
    exact ⟨p,r,q⟩
  obtain ⟨i,hi,j,hj,k⟩:=h s e.1 g
  have q:=b _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow e hi hj k⟩)
  rw [Finset.card_insert_of_notMem hi] at q
  omega


end UV.LocalNormal
