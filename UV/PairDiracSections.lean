import UV.PairDiracCoefficients
import UV.PairDiracVary

/-! All labelled Dyson coefficients of the gauged packet. An
arbitrary finite Hermitian section may be used. A label is placed
at each admissible occurrence, regardless of multiplicities in V. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

def response (z : Line) (B : Mat J) (V : ι → Mat J) :
    List Bool → Finset ι → Mat J
  | [],S => if S=∅ then 1 else 0
  | c::cs,S => blockR (chooseLine z c) B *
      (response z B V cs S + ∑ i∈S.attach,V i.val*response z B V (c::cs) (S.erase i.val))
termination_by cs S => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

theorem response_cons (z : Line) (B : Mat J) (V : ι → Mat J)
    (c : Bool) (cs : List Bool) (S : Finset ι) :
    response z B V (c::cs) S = blockR (chooseLine z c) B *
      (response z B V cs S + ∑ i∈S,V i*response z B V (c::cs) (S.erase i)) := by
  rw [response]
  congr 2
  exact Finset.sum_attach S (fun i => V i*response z B V (c::cs) (S.erase i))

theorem response_cont {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (cs : List Bool) (S : Finset ι) (s : Bool) :
    Continuous (fun w => response (w,s) B V cs S) := by
  induction cs,S using jet_induct with
  | start S => simp only [response];exact continuous_const
  | stepper c cs S ih jf =>
    have hc : Continuous (fun w => blockR (chooseLine (w,s) c) B) := by
      cases c
      · exact block_cont h s
      · exact continuous_const (y:=blockR fixed B)
    conv => arg 1;ext w;rw [response_cons]
    exact hc.mul (ih.add (continuous_finset_sum _ fun i hi => continuous_const.mul (jf i hi)))

theorem response_fresh (z : Line) (V : ι → Mat J) (cs : List Bool)
    (S : Finset ι) {a : ι} (ha : a∉S)
    {P : ℝ → Mat J} {t : ℝ} (hp : HasDerivAt P (V a) t) (h : IsHermitian (P t)) :
    HasDerivAt (fun r => response z (P r) V cs S)
      (response z (P t) V cs (insert a S)) t := by
  induction cs,S using jet_induct with
  | start S => simp only [response,Finset.insert_ne_empty,if_false];exact hasDerivAt_const _ _
  | stepper c cs S ih jf =>
    have h₀ := block_vary h (chooseLine z c) hp rfl
    have hd := HasDerivAt.fun_sum (u:=S) (fun i hi =>
      (jf i hi (fun hh => ha (Finset.mem_of_mem_erase hh))).const_mul (V i))
    have hh := h₀.fun_mul ((ih ha).fun_add hd)
    conv => arg 1;ext r;rw [response_cons]
    convert hh using 1
    rw [response_cons,Finset.sum_insert ha,Finset.erase_insert ha]
    have e : ∀ i∈S, (insert a S).erase i=insert a (S.erase i) :=
      fun i hi => Finset.erase_insert_of_ne (by rintro rfl; contradiction)
    rw [Finset.sum_congr rfl (fun i hi => congrArg
      (fun R => V i*response z (P t) V (c::cs) R) (e i hi))]
    rw [response_cons z (P t) V c cs S]
    simp only [mul_add,Matrix.mul_assoc,Finset.mul_sum]
    abel

end UV.PairPlane.Diagonal
