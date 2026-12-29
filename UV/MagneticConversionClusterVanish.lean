import UV.MagneticConversionClusterConnected

/-! Cancellation in the connected logarithm across an independent split. The proof also covers arbitrary nonidentical and complex factors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I]

def Mixed (p:I→Bool) (s:Finset I):Prop:=∃ i∈s,∃ j∈s,p i≠p j

def Independent (p:I→Bool) (M:Table I):Prop:=
  ∀ s:Finset I,∀ b:Bool,M s=M (s.filter (fun i=>p i=b))*M (s.filter (fun i=>p i≠b))

theorem vanish {p:I→Bool} {M:Table I} (e:M ∅=1) (h:Independent p M)
    {s:Finset I} (a:Mixed p s):connected M s=0:=by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i,hi,j,hj,ne⟩:=a
    have ns:s.Nonempty:=⟨i,hi⟩
    let r:=s.min' ns
    have hr:r∈s:=s.min'_mem _
    let A:=s.filter (fun i=>p i=p r)
    let B:=s.filter (fun i=>p i≠p r)
    have rA:r∈A:=Finset.mem_filter.mpr ⟨hr,rfl⟩
    have l:A⊆s:=Finset.filter_subset _ _
    have prop:¬s⊆A:=by
      intro bad
      exact ne ((Finset.mem_filter.mp (bad hi)).2.trans (Finset.mem_filter.mp (bad hj)).2.symm)
    have nA:A.Nonempty:=⟨r,rA⟩
    have u:A.min' nA=r:=(A.min'_le _ rA).antisymm (Finset.min'_subset nA l)
    have z:blocks A r ⊆ (blocks s r).erase s:=by
      intro t ht
      obtain ⟨sub,m⟩:=mem_blocks.mp ht
      exact Finset.mem_erase.mpr ⟨fun f=>prop (by rwa [f] at sub),
        mem_blocks.mpr ⟨sub.trans l,m⟩⟩
    have v:∀ t∈(blocks s r).erase s,t∉blocks A r→connected M t*M (s\t)=0:=by
      intro t ht b
      obtain ⟨_,w⟩:=Finset.mem_erase.mp ht
      obtain ⟨g,k⟩:=mem_blocks.mp w
      rw [ih t (smaller ht) (by
        by_contra none
        apply b
        exact mem_blocks.mpr ⟨fun x hx=>Finset.mem_filter.mpr ⟨g hx,
          by_contradiction fun q=>none ⟨x,hx,r,k,q⟩⟩,k⟩),zero_mul]
    have f:∀ t∈blocks A r,M (s\t)=M (A\t)*M B:=by
      intro t ht
      have d:∀ x∈t,p x=p r:=fun _ hx=>(Finset.mem_filter.mp ((mem_blocks.mp ht).1 hx)).2
      rw [h _ (p r)]
      congr 2
      · ext x; simp [A,and_assoc,and_comm]
      · ext x
        simp only [B,Finset.mem_filter,Finset.mem_sdiff]
        exact ⟨fun q=>⟨q.1.1,q.2⟩,fun q=>⟨⟨q.1,fun m=>q.2 (d x m)⟩,q.2⟩⟩
    rw [cumulant M ns,←Finset.sum_subset z v,sub_eq_zero,h s (p r)]
    have q:=recover M e nA
    rw [u] at q
    change M A*M B=_
    rw [←q,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [f t ht,mul_assoc]


end Cluster
end UV.Conversion
