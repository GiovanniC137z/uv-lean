import UV.PhotonLimitCoins

/-! Uniform comparison of power moments with descending factorials on a finite grid. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


theorem step (i r:ℕ):((i.descFactorial (r+1)):ℝ)=((i:ℝ)-r)*(i.descFactorial r:ℝ):=by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt r i with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,mul_zero,mul_zero]

theorem imbalance (r:ℕ) {i n:ℕ} (l:i≤n):
    ((i:ℝ)^r-(i.descFactorial r:ℝ))*n≤(r:ℝ)^2*(n:ℝ)^r:=by
  have b (j:ℕ):(i.descFactorial j:ℝ)≤(n:ℝ)^j:=by
    exact_mod_cast (Nat.descFactorial_le_pow i j).trans (Nat.pow_le_pow_left l _)
  have l':(i:ℝ)≤n:=by exact_mod_cast l
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [step,Nat.cast_succ,pow_succ,pow_succ (n:ℝ)]
    calc
      _=(i:ℝ)*(((i:ℝ)^r-(i.descFactorial r:ℝ))*n)+(r:ℝ)*n*(i.descFactorial r:ℝ):=by ring
      _≤(n:ℝ)*((r:ℝ)^2*(n:ℝ)^r)+(r:ℝ)*n*(n:ℝ)^r:=add_le_add
          ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (mul_le_mul_of_nonneg_right l' (by positivity))) (mul_le_mul_of_nonneg_left (b r) (by positivity))
      _≤_:=by
        have :0≤(r:ℝ)*n*(n:ℝ)^r:=by positivity
        linarith [show 0≤(n:ℝ)*(n:ℝ)^r by positivity]

end Spectral
end UV.PhotonLimit
