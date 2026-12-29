import UV.PhotonLimitCoins

/-! Exact binomial moments, also for the vanishing finite differences of constant kernels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

include h p
theorem binomial (n r:ℕ):
    (∫ i,(i.choose r:ℝ) ∂coins a n F)=(n.choose r:ℝ)*F (r*a):=by
  induction n generalizing F r with
  | zero=>
    rw [coins,integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (h.single le_rfl)]
    cases r <;> simp
  | succ n ih=>
    rw [next,ih (h.diff p)]
    cases r with
    | zero=>
      rw [show (fun i:ℕ=>((i+1).choose 0:ℝ))=fun i=>(i.choose 0:ℝ) by simp,ih (h.advance p)]
      simp [drop,shift]
    | succ r=>
      simp only [Nat.choose_succ_succ,Nat.cast_add]
      rw [integral_add (int_coins ..) (int_coins ..),ih (h.advance p),ih (h.advance p)]
      unfold drop shift
      simp only [Nat.cast_succ,Nat.cast_zero,zero_add,add_mul,one_mul,Nat.succ_eq_add_one]
      ring

theorem descending (n r:ℕ):
    (∫ i,(i.descFactorial r:ℝ) ∂coins a n F)=(n.descFactorial r:ℝ)*F (r*a):=by
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [integral_const_mul,binomial h p,mul_assoc]

theorem mass_coins (n:ℕ):(coins a n F).real univ=F 0:=by
  simpa using binomial h p n 0

end Spectral
end UV.PhotonLimit
