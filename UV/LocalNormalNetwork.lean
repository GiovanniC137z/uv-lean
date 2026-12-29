import UV.LocalNormalTree

/-! A matter component can be an entire charged cycle or a connected family of spinor and scalar lines. Loops, parallel edges and isolated vertices are retained. -/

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
variable {I:Type} {m:ℕ}

structure Network (n m:ℕ) (I:Type) where
  src:Fin m→Fin (n+1)
  dst:Fin m→Fin (n+1)
  tag:Fin (n+1)→I
  same:∀ e,tag (src e)=tag (dst e)
  components:∀ q:Fin (n+1)→Bool,(∀ e,q (src e)=q (dst e))→
    ∃ g:I→Bool,∀ i,g (tag i)=q i

namespace Network
variable (G:Network n m I)

def Edge (i j:V):Prop:=∃ e,G.src e=i ∧ G.dst e=j ∨ G.src e=j ∧ G.dst e=i

def region [Fintype I] (q:I→Bool) (x:Rel) (d:ℝ):Prop:=
  Mixed q Finset.univ ∧ ∀ i j,q (G.tag i)≠q (G.tag j)→d≤‖anchor x i-anchor x j‖

def near (x:Rel) (d:ℝ) (i j:V):Prop:=G.Edge i j ∨ ‖anchor x i-anchor x j‖≤d

def AtCut [Fintype I] (x:Rel) (d:ℝ):Prop:=
  d=0 ∨ ∃ q:I→Bool,G.region q x d

def distances (x:Rel):Finset ℝ:=insert 0 (Finset.univ.image
  (fun y:V × V=>‖anchor x y.1-anchor x y.2‖))

theorem split_cut [Fintype I] {s:Finset V} (o:0∈s) (w:s≠Finset.univ)
    (h:∀ i,i∉s→∀ j∈s,¬G.Edge i j):
    ∃ q:I→Bool,Mixed q Finset.univ ∧ ∀ i,q (G.tag i)=decide (i∈s):=by
  have a (e:Fin m):decide (G.src e∈s)=decide (G.dst e∈s):=by
    by_cases u:G.src e∈s <;> by_cases v:G.dst e∈s
    · simp [u,v]
    · exact False.elim (h _ v _ u ⟨e,Or.inr ⟨rfl,rfl⟩⟩)
    · exact False.elim (h _ u _ v ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
    simp [u,v]
  obtain ⟨q,b⟩:=G.components (fun i=>decide (i∈s)) a
  have t:∃ i,i∉s:=by
    by_contra! y
    exact w (Finset.eq_univ_of_forall y)
  obtain ⟨i,z⟩:=t
  exact ⟨q,⟨G.tag 0,Finset.mem_univ _,G.tag i,Finset.mem_univ _,by rw [b,b];simp [o,z]⟩,b⟩

end Network


end UV.LocalNormal
