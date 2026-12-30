import UV.TorBubbleSymmetry

/-! Summing each internal polarization before taking the absolute
value. The scalar chain law follows from tensor cancellation. -/
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace UV.SoftMass.Torus
open EuclideanLattice

abbrev Polar (Q : DiracMomentum) := {a : Fin 4 // Q a = 0}

def contract (L m e : ℝ) (Q : DiracMomentum) (i j : Polar Q) :
    (n : ℕ) → (Fin n → Index 4) → ℝ
  | 0, _ => if i=j then 1 else 0
  | n+1,ks => ∑ a : Polar Q, tensor L m e Q (ks 0) i a *
      contract L m e Q a j n (fun t => ks t.succ)

theorem tensor_sum {m L : ℝ} (hm : 0<m) (hL : 0<L) (e : ℝ)
    (Q : DiracMomentum) (i j : Polar Q) :
    HasSum (fun k => tensor L m e Q k i j) (if i=j then bubble L m e i Q else 0) := by
  split
  next h => subst j; simp_rw [diagonal];exact (bubble_sum hL hm e _ _).hasSum
  next h => exact off_sum (fun e => h (Subtype.ext e)) i.property hm hL e

theorem two_sums {X Y : Type} {f : X → ℝ} {g : Y → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : X × Y => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem contract_sum {m L : ℝ} (hm : 0<m) (hL : 0<L) (e : ℝ)
    (Q : DiracMomentum) (i j : Polar Q) (n : ℕ) :
    HasSum (contract L m e Q i j n) (if i=j then (bubble L m e i Q)^n else 0) := by
  induction n generalizing i with
  | zero =>
    simp [contract]
  | succ n ih =>
    apply (Fin.consEquiv (fun _ : Fin (n+1) => Index 4)).hasSum_iff.mp
    have g (a : Polar Q) := two_sums (tensor_sum hm hL e Q i a) (ih a)
    have h := hasSum_sum (s:=Finset.univ) (fun a _ => g a)
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
    simp only [mul_ite,mul_zero,←pow_succ'] at h
    exact h.congr_fun fun k => by simp [Fin.consEquiv,contract]

theorem tensor_rate (L m e : ℝ) (Q : DiracMomentum) (k : Index 4) (i j : Fin 4) :
    tensor L m e Q k i j = tensor 0 m e Q k i j * exp (-L*rate Q k) := by
  simp only [tensor,rate,mul_zero,zero_mul,exp_zero,mul_one]
  rw [show -L*(2*(‖gridPoint 1 k‖+‖gridPoint 1 k+Q‖)) =
    -2*L*(‖gridPoint 1 k‖+‖gridPoint 1 k+Q‖) by ring]
  ring

theorem contract_rate (L m e : ℝ) (Q : DiracMomentum) (i j : Polar Q) (n : ℕ)
    (ks : Fin n → Index 4) :
    contract L m e Q i j n ks = contract 0 m e Q i j n ks * exp (-L*∑ a, rate Q (ks a)) := by
  induction n generalizing i with
  | zero => simp [contract]
  | succ n ih =>
    rw [contract,contract,Fin.sum_univ_succ,mul_add,exp_add,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [tensor_rate,ih]
    ring

end UV.SoftMass.Torus
