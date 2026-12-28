import UV.PairDiracCarrier
import UV.PairDiracSections

/-! Each finite response has exactly the original total transfer.
On every sufficiently large section the selected spin block is
the unrooted jet of the full packet. No convergence of truncated
matrix products is required. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    (z : Line) (u q : ι → Momentum) {p : K → Momentum} (hp : Function.Injective p)

def waves (p : K → Momentum) (u q : ι → Momentum) (a : ι) := vertex p (q a) (u a)

include hp
theorem identify (cs : List Bool) (S : Finset ι) (i j : K)
    (hs : Contains p q i S) :
    slot (response z (grid p) (waves p u q) cs S) i j=
      if p j=p i+∑ a∈S,q a then jet z u q ∅ cs S (p i) else 0 := by
  induction cs,S using jet_induct generalizing i with
  | start S =>
    by_cases h : S=∅
    · simp only [h,jet.eq_1,response.eq_1,if_true,slot_one,Finset.sum_empty,add_zero,
        hp.eq_iff,eq_comm (a:=i) (b:=j)]
    · simp only [jet.eq_1,response.eq_1,if_neg h,ite_self];rfl
  | stepper c cs S ih jf =>
    let V := waves p u q
    let w := chooseLine z c
    have hclear : blockGap w (grid p)*response z (grid p) V (c::cs) S =
        response z (grid p) V cs S+∑ a∈S,V a*response z (grid p) V (c::cs) (S.erase a) := by
      rw [response_cons,←mul_assoc,block_id (grid_hermitian p),one_mul]
    have he := congrArg (project i j) hclear
    simp only [map_add,map_sum,project_eq,V,apply_gap,ih i hs] at he
    have hx (a : ι) (ha : a∈S) :
        slot (waves p u q a*response z (grid p) (waves p u q) (c::cs) (S.erase a)) i j=
        if p j=p i+∑ b∈S,q b then diracSlash (u a) *
          walk ∅ q a (jet z u q ∅ (c::cs) (S.erase a)) (p i) else 0 := by
      obtain ⟨l,hl⟩ := next_site hs ha
      rw [waves,apply_vertex hp _ _ _ j hl,jf a ha l (rest_sites hs ha hl),hl,
        add_assoc,Finset.add_sum_erase S q ha,empty_walk _ _ _ (Finset.notMem_empty a),
        mul_ite,mul_zero]
    rw [Finset.sum_congr rfl hx,Finset.sum_ite_irrel,Finset.sum_const_zero] at he
    apply_fun (fun A => gap w (p i)*A) using
      Function.LeftInverse.injective (g:=fun A => kernel w (p i)*A)
        (by intro A;dsimp;rw [←mul_assoc,kernel_gap,one_mul])
    dsimp only
    rw [he]
    split
    · exact (step z u q ∅ c cs S (p i)).symm
    · simp

end UV.PairPlane.Diagonal
