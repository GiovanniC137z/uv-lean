import UV.WilsonChargeDetBound
import Mathlib.Analysis.Matrix.Order

/-! Absolute sums of the finite polarization traces on connected quadratic photon rings. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate
namespace UV.PhotonRings

private theorem trace_product_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : ‖(A*B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have traceSum : (A*B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [traceSum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, WilsonCharge.frobenius_square, WilsonCharge.frobenius_square]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  rw [Fintype.sum_prod_type (f := fun p : ι × ι => ‖A p.1 p.2‖^2),
    Fintype.sum_prod_type (f := fun p : ι × ι => ‖B p.2 p.1‖^2),
    sum_comm (f := fun i j => ‖B j i‖^2)] at cs
  exact cs

private theorem two_ring {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    ‖(A^2).trace‖ = ‖A‖^2 := by
  have g : (Aᴴ * A).trace = (WilsonCharge.squareSum A : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, mul_apply, conjTranspose_apply, Complex.star_def,
      WilsonCharge.squareSum, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    rfl
  rw [h.eq] at g
  rw [pow_two, g, Complex.norm_real, Real.norm_eq_abs,
    ← WilsonCharge.frobenius_square, abs_of_nonneg (sq_nonneg _)]

/-- The dimension of the finite polarization space may vary with the nonzero
mode. A signed Hermitian vertex may cancel in the first ring. Its second ring
is exactly its squared Hilbert–Schmidt norm at that same momentum. -/
theorem all_rings_iff {P : Type*} {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (M : (p : P) → Matrix (ι p) (ι p) ℂ) (hM : ∀ p, (M p).IsHermitian) :
    (∀ n : ℕ, 0 < n → Summable fun p => ‖((M p)^n).trace‖) ↔
      Summable (fun p => ‖(M p).trace‖) ∧ Summable (fun p => ‖M p‖^2) := by
  constructor
  · intro hall
    exact ⟨by simpa using hall 1 (by decide), by simpa only [two_ring (hM _)] using hall 2 (by decide)⟩
  rintro ⟨one, two⟩
  let C := ∑' p, ‖M p‖^2
  have bnd (p : P) : ‖M p‖ ≤ Real.sqrt C := by
    exact (Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).mpr
      (two.le_tsum p (fun _ _ => sq_nonneg _))
  have powBound (p : P) (n : ℕ) : ‖(M p)^(n+1)‖ ≤ ‖M p‖^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ _ (n+1), pow_succ _ (n+1)]
      exact (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  intro n hn
  match n with
  | 0 => omega
  | 1 => simpa using one
  | k+2 =>
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (two.mul_left ((Real.sqrt C)^k))
    intro p
    calc
      ‖((M p)^(k+2)).trace‖ ≤ ‖(M p)^(k+1)‖ * ‖M p‖ := by
        rw [pow_succ _ (k+1)]
        exact trace_product_le _ _
      _ ≤ ‖M p‖^(k+1) * ‖M p‖ := mul_le_mul_of_nonneg_right (powBound p k) (norm_nonneg _)
      _ = ‖M p‖^k * ‖M p‖^2 := by ring
      _ ≤ (Real.sqrt C)^k * ‖M p‖^2 := by gcongr; exact bnd p

private theorem cyclic_power_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H S : Matrix ι ι ℂ) (n : ℕ) :
    ((H*(S*S))^n).trace = ((S*H*S)^n).trace := by
  cases n with
  | zero => simp
  | succ k =>
    have factor (j : ℕ) : (S*H*S)^(j+1) = S * ((H*(S*S))^j * H * S) := by
      induction j with
      | zero => simp [mul_assoc]
      | succ j ih => rw [pow_succ _ (j+1), ih, pow_succ]; simp only [mul_assoc]
    rw [factor, trace_mul_comm S, pow_succ]
    simp only [mul_assoc]

open scoped MatrixOrder ComplexOrder

/-- The alternating contraction H D and the Hermitian matrix obtained by
inserting the positive square root of D have the same cyclic traces, even for
singular D. Both series on the right are on the physical polarization space. -/
theorem covariance_ring_criterion {P : Type*} {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (H D : (p : P) → Matrix (ι p) (ι p) ℂ)
    (hH : ∀ p, (H p).IsHermitian) (hD : ∀ p, (D p).PosSemidef) :
    let M := fun p => CFC.sqrt (D p) * H p * CFC.sqrt (D p)
    (∀ n : ℕ, 0 < n → Summable fun p => ‖((H p * D p)^n).trace‖) ↔
      Summable (fun p => ‖(M p).trace‖) ∧ Summable (fun p => ‖M p‖^2) := by
  intro M
  have hm (p : P) : (M p).IsHermitian := by
    have hs := (CFC.sqrt_nonneg (D p)).posSemidef.isHermitian
    simpa only [hs.eq, M] using isHermitian_conjTranspose_mul_mul (CFC.sqrt (D p)) (hH p)
  have traces (p : P) (n : ℕ) : ((H p * D p)^n).trace = ((M p)^n).trace := by
    simpa only [M, CFC.sqrt_mul_sqrt_self (D p) (hD p).nonneg] using
      cyclic_power_trace (H p) (CFC.sqrt (D p)) n
  simp_rw [traces]
  exact all_rings_iff M hm

end UV.PhotonRings
