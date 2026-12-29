import UV.LocalNormalNetwork

/-! Maximize the minimum crossing distance over cuts respecting the matter components. The maximum is witnessed by a vertex pair or is zero. -/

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
namespace Network
variable (G:Network n m I)

variable [Fintype I]

theorem next_cut (x:Rel) (d:ℝ) (h:¬Crosses (G.near x d)):
    ∃ y∈distances x,d<y ∧ G.AtCut x y:=by
  unfold Crosses at h
  push Not at h
  obtain ⟨s,o,w,z⟩:=h
  obtain ⟨q,g,b⟩:=G.split_cut o w (fun i a j t e=>z i a j t (Or.inl e))
  let U:Finset (V × V):=Finset.univ.filter (fun y=>q (G.tag y.1)≠q (G.tag y.2))
  have u:U.Nonempty:=by
    have r:∃ i,i∉s:=by
      by_contra! l
      exact w (Finset.eq_univ_of_forall l)
    obtain ⟨i,k⟩:=r
    exact ⟨(i,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [b,k,o]⟩⟩
  obtain ⟨⟨i,j⟩,a,k⟩:=U.exists_min_image
    (fun y:V × V=>‖anchor x y.1-anchor x y.2‖) u
  refine ⟨‖anchor x i-anchor x j‖,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩),?_,Or.inr ⟨q,g,?_⟩⟩
  · have v:q (G.tag i)≠q (G.tag j):=(Finset.mem_filter.mp a).2
    rw [b,b] at v
    by_cases t:i∈s <;> by_cases l:j∈s
    · simp [t,l] at v
    · rw [norm_sub_rev];exact lt_of_not_ge fun e=>z j l i t (Or.inr e)
    · exact lt_of_not_ge fun e=>z i t j l (Or.inr e)
    simp [t,l] at v
  intro i j e
  exact k (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)

theorem bottleneck (x:Rel):∃ d:ℝ,0≤d ∧ G.AtCut x d ∧ Crosses (G.near x d):=by
  classical
  let U:=(distances x).filter (G.AtCut x)
  have o:0∈U:=Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,Or.inl rfl⟩
  obtain ⟨d,a,h⟩:=U.exists_max_image id ⟨0,o⟩
  refine ⟨d,h 0 o,(Finset.mem_filter.mp a).2,?_⟩
  by_contra b
  obtain ⟨y,v,c,k⟩:=G.next_cut x d b
  exact c.not_ge (h y (Finset.mem_filter.mpr ⟨v,k⟩))

end Network
end UV.LocalNormal
