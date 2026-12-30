import UV.TorBubbleUpper
import UV.TorBubbleCost

/-! A two-sided comparison in inverse order at short positive depths,
uniform in the contractions of the transverse indices. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace UV.SoftMass.Torus
open EuclideanLattice

def polCount (Q : DiracMomentum) : ℝ := Fintype.card (Polar Q)

theorem pol_nonneg (Q : DiracMomentum) : 0 ≤ polCount Q := by unfold polCount;positivity

theorem contract_majorant {m L d : ℝ} (hm : 0<m) (hd : 0<d) (h : d ≤ L)
    (e : ℝ) (Q : DiracMomentum) (i j : Polar Q) (n : ℕ) (ks : Fin n → Index 4) :
    |contract L m e Q i j n ks| ≤ (polCount Q)^n * ∏ a, env d m e Q (ks a) := by
  induction n generalizing i with
  | zero =>
    rw [contract]
    split <;> simp
  | succ n ih =>
    rw [contract,Fin.prod_univ_succ,pow_succ']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have b (a : Polar Q) :
        |tensor L m e Q (ks 0) i a * contract L m e Q a j n (fun t => ks t.succ)| ≤
        env d m e Q (ks 0)*((polCount Q)^n * ∏ t : Fin n, env d m e Q (ks t.succ)) := by
      rw [abs_mul]
      exact mul_le_mul (env_dominates hm hd h e Q (ks 0) i a) (ih a _) (abs_nonneg _)
        (env_pos _ _ _ _ _)
    refine (Finset.sum_le_sum fun a _ => b a).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,polCount]
    ring

def constCost (m e : ℝ) (Q : DiracMomentum) (n : ℕ) := (polCount Q * major m e Q)^n

theorem major_nonneg (m e : ℝ) (Q : DiracMomentum) : 0 ≤ major m e Q := by
  apply integral_nonneg
  intro x
  unfold cover weight
  positivity

theorem route_upper {m L d : ℝ} (hm : 0<m) (hd : 0<d) (h : d ≤ L) (h1 : d≤1)
    (e : ℝ) (Q : DiracMomentum) (i : Polar Q) (n : ℕ) :
    routeCost m e Q i n L ≤ ENNReal.ofReal (constCost m e Q n) *
      ENNReal.ofReal (d^(2*n))⁻¹ := by
  obtain ⟨hs,hb⟩ := env_bound hm hd h1 e Q
  have hi := (product_sum hs n).mul_left ((polCount Q)^n)
  have hp := pol_nonneg Q
  have hn (ks : Fin n → Index 4) : 0 ≤ (polCount Q)^n * ∏ a, env d m e Q (ks a) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => env_pos _ _ _ _ _)
  have h0 := major_nonneg m e Q
  refine (ENNReal.tsum_le_tsum (fun ks => ENNReal.ofReal_le_ofReal
    (contract_majorant hm hd h e Q i i n ks))).trans ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg hn hi.summable,hi.tsum_eq,constCost,
      ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow,pow_mul,mul_assoc,←div_eq_mul_inv,←div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg (env_pos d m e Q)) hb n) (by positivity)

end UV.SoftMass.Torus
