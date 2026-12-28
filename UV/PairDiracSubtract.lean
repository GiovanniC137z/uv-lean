import UV.PairDiracExtensional

/-! Subtracting the constant mode at one additional potential gives
exactly the zero-transfer coefficient on that label. All other
subtractions are kept in place. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool}

theorem walk_sub {A B C : Momentum → Spin} {i : ι}
    (hi : i≠a) (e : ∀ k,A k-B k=C k) (he : q i=r i) (k : Momentum) :
    walk M q i A k-walk (insert a M) q i B k=walk M r i C k := by
  have hn : i∈insert a M ↔ i∈M := by simp [hi]
  simp only [walk,hn,←he]
  split
  · rw [sub_sub_sub_comm,e,e]
  · exact e _

theorem constant_insert (hm : a∉M) (ha : a∈S)
    (hr : ∀ i,i≠a → q i=r i) (hv : r a=0) (k : Momentum) :
    jet z u q M cs S k-jet z u q (insert a M) cs S k=
      jet z u r M cs S k := by
  induction cs,S using jet_induct generalizing k with
  | start S =>
    have h : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨a,ha⟩
    simp [jet,h]
  | stepper c cs S ih jf =>
    rw [jet_cons z u q M,jet_cons z u q (insert a M),jet_cons z u r M,←mul_sub,
      add_sub_add_comm,ih ha,←Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [←mul_sub]
    congr 1
    by_cases hia : i=a
    · subst i
      have h₁ : jet z u q (insert a M) (c::cs) (S.erase a)=jet z u q M (c::cs) (S.erase a) :=
        jet_local (fun j hj => by simp [Finset.ne_of_mem_erase hj]) (fun _ _ => rfl)
      have h₂ : jet z u q M (c::cs) (S.erase a)=jet z u r M (c::cs) (S.erase a) :=
        jet_omit (Finset.notMem_erase _ _) hr
      simp only [h₁,h₂,walk,hm,Finset.mem_insert_self,if_true,if_false,hv,add_zero]
      abel
    · exact walk_sub hia (jf i hi (Finset.mem_erase.mpr ⟨Ne.symm hia,ha⟩)) (hr i hia) k

end UV.PairPlane.Diagonal
