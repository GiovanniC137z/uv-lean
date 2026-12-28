import UV.PairDiracRepairRecursion

/-! Exponentiate the relative vacuum logarithm, then compare a tested source and its full vacuum normalization. These are equalities of finite-order coefficients. They need no assumption on convergence in electric charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

namespace Coeff

def exponential (c : ℂ) (L : ℕ → Coeff) :=
  solve (fun n => if n = 0 then [Term.constant c] else [])
    (fun n i => scale ((n:ℂ)⁻¹ * ((n-i:ℕ):ℂ)) (L (n-i)))

theorem exponential_good (c : ℂ) {L : ℕ → Coeff} (hl : ∀ n,Good (L n)) (n : ℕ) :
    Good (exponential c L n) := by
  apply solve_good _ (fun _ _ _ => good_scale _ (hl _))
  intro k
  split
  · exact singleton (Term.good_const c)
  · simp [Good]

theorem exponential_zero (c : ℂ) (L : ℕ → Coeff) :
    sum (exponential c L 0) = c := by
  unfold exponential
  rw [solve_value]
  simp [sum,Term.value_const]

theorem exponential_step (c : ℂ) (L : ℕ → Coeff) (n : ℕ) :
    ((n+1:ℕ):ℂ)*sum (exponential c L (n+1)) =
      ∑ i : Fin (n+1),((n+1-i.val:ℕ):ℂ)*sum (L (n+1-i.val))*sum (exponential c L i.val) := by
  unfold exponential
  rw [solve_value,if_neg (Nat.succ_ne_zero _),show sum [] = 0 from rfl,
    zero_add,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [sum_scale,←mul_assoc,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

def derivative (D : ℕ → Coeff) (n : ℕ) := scale ((n+1:ℕ):ℂ) (D (n+1))

theorem normalize_source (p : Parameters)
    {D A : ℕ → Coeff} (hd : ∀ n,Good (D n)) (ha : ∀ n,Good (A n)) (n : ℕ) :
    let c := (zeroChargeVacuum p.model p.T:ℂ)
    c ≠ 0 ∧ Good (quotient c A D n) ∧ Good (quotient c (derivative D) D n) ∧
      c * sum (quotient c A D n) +
        (∑ i : Fin n,sum (D (n-i.val))*sum (quotient c A D i.val)) = sum (A n) := by
  intro c
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (vacuum_product p.model p.ht.le).1).ne'
  exact ⟨hc,quotient_good c ha hd _,quotient_good c
    (fun _ => good_scale _ (hd _)) hd _,quotient_value hc A D n⟩

end Coeff

end UV.FixedShell
