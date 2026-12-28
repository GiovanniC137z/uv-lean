import UV.PairDiracRepairRemoval

/-! Extract fixed electric orders without a small-hopping condition. The noncommutative fields can be arbitrary finite collections of contacts with strictly positive marked order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Ring A] [Algebra ℂ A] {J : Type} [Fintype J]

def jet (V : J → A) (order : J → ℕ) (z : ℂ) (j : J) := z^(order j) • V j
def chainWord (V : J → A) {n : ℕ} (w : Fin n → J) := (List.ofFn (fun i => V (w i))).prod
def electricDegree (order : J → ℕ) {n : ℕ} (w : Fin n → J) := ∑ i,order (w i)

omit [Fintype J] in
theorem degree_ge (order : J → ℕ) (ho : ∀ j,0<order j) {n : ℕ} (w : Fin n → J) :
    n ≤ electricDegree order w := by
  simpa only [electricDegree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] using
    (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin n => 1)
      (g:=fun i => order (w i)) (fun i _ => ho (w i)))

omit [Fintype J] [Algebra ℂ A] in
theorem word_cons (V : J → A) {n : ℕ} (j : J) (w : Fin n → J) :
    chainWord V (Fin.cons j w) = V j * chainWord V w := by
  simp [chainWord,List.ofFn_succ]

omit [Fintype J] in
theorem degree_cons (order : J → ℕ) {n : ℕ} (j : J) (w : Fin n → J) :
    electricDegree order (Fin.cons j w) = order j + electricDegree order w := by
  simp [electricDegree,Fin.sum_univ_succ]

theorem expansion (V : J → A) (order : J → ℕ) (z : ℂ) (n : ℕ) :
    (∑ j,jet V order z j)^n =
      ∑ w : Fin n → J, z^(electricDegree order w) • chainWord V w := by
  induction n with
  | zero => simp [electricDegree,chainWord]
  | succ n ih =>
    rw [pow_succ',ih,Finset.sum_mul,
      ←(Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp
        (fun w => z^(electricDegree order w) • chainWord V w),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    change jet V order z j * (z^(electricDegree order w) • chainWord V w) =
      z^(electricDegree order (Fin.cons j w)) • chainWord V (Fin.cons j w)
    rw [jet,degree_cons,word_cons,pow_add,mul_smul,smul_mul_assoc,mul_smul_comm]

end UV.FixedShell
