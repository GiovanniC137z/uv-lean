import UV.ThermalPairReadoutWick

/-! Index the literal expansion of a product of real standing photon
modes by one sharp creation bit for each of the physical occurrences. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open scoped NNReal

def sharpAssignment {n : ℕ} (a : Fin n → TimedReadout) (b : Fin n → Bool) : List Timed :=
  List.ofFn fun i => ((b i,(a i).1),(a i).2)

private def splitHead (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun b := (b 0,fun i => b i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv b := funext (Fin.cases rfl fun _ => rfl)
  right_inv p := by cases p; rfl

theorem sharpWords_assignment_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (a : Fin n → TimedReadout) (f : List Timed → R) :
    ((sharpWords (List.ofFn a)).map f).sum =
      ∑ b : Fin n → Bool, f (sharpAssignment a b) := by
  induction n generalizing f with
  | zero => simp [sharpWords,sharpAssignment]
  | succ n ih =>
    rw [← Equiv.sum_comp (splitHead n).symm (fun b => f (sharpAssignment a b))]
    rw [Fintype.sum_prod_type,Fintype.sum_bool,List.ofFn_succ,sharpWords,List.map_append,
      List.sum_append,List.map_map,List.map_map]
    have val (e : Bool) (b : Fin n → Bool) : sharpAssignment a ((splitHead n).symm (e,b)) =
        ((e,(a 0).1),(a 0).2) :: sharpAssignment (fun i => a i.succ) b := by
      simp only [sharpAssignment,List.ofFn_succ]
      rfl
    simp_rw [val]
    simp only [Function.comp_def]
    rw [ih,ih,add_comm]

end UV.ThermalPair.PhotonTrace
