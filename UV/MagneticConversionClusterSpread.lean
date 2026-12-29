import UV.MagneticConversionClusterMass

/-! A cut separated by a fixed fraction of the spatial spread. Maximizing a reachable set also handles coincident samples. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

theorem spread (x:ι→S) (i:ι) (r:ℝ) (p:0≤r) (e:‖x i‖=0):
    (∀ j,‖x j‖≤(Fintype.card ι:ℝ)*r) ∨
      ∃ q:ι→Bool,Mixed q Finset.univ ∧ ∀ j k,q j≠q k→ r≤‖x j-x k‖:=by
  let U:Finset (Finset ι):=Finset.univ.filter fun s=>i∈s ∧
    ∀ j∈s,‖x j‖≤(s.card:ℝ)*r
  have y:U.Nonempty:=by
    refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [e,p]⟩⟩
  obtain ⟨s,g,t⟩:=U.exists_max_image Finset.card y
  obtain ⟨hi,a⟩:=(Finset.mem_filter.mp g).2
  by_cases b:∀ k,k∈s
  · left
    exact fun j=>(a j (b j)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_univ s) p)
  obtain ⟨k,hk⟩:=not_forall.mp b
  right
  have u (j l:ι) (hj:j∈s) (hl:l∉s):r≤‖x j-x l‖:=by
    by_contra! z
    have v:insert l s∈U:=by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_of_mem hi,?_⟩
      intro m hm
      rw [Finset.card_insert_of_notMem hl,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rcases Finset.mem_insert.mp hm with rfl|w
      · have d:=norm_sub_le (x j) (x j-x m)
        rw [sub_sub_cancel] at d
        linarith [a j hj]
      · exact (a m w).trans (le_add_of_nonneg_right p)
    have f:=t _ v
    rw [Finset.card_insert_of_notMem hl] at f
    omega
  refine ⟨fun j=>decide (j∈s),⟨i,Finset.mem_univ _,k,Finset.mem_univ _,by simp [hi,hk]⟩,?_⟩
  intro j l z
  by_cases m:j∈s <;> by_cases w:l∈s
  · simp [m,w] at z
  · exact u j l m w
  · rw [norm_sub_rev];exact u l j w m
  · simp [m,w] at z


end Cluster
end UV.Conversion
