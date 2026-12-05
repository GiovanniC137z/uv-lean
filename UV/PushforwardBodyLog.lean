import UV.PushforwardSourceHessian
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The finite logarithm for a complex scalar body plus an even nilpotent
coefficient, and the actual smooth branch used in the source Hessian. -/
noncomputable section
open Filter NormedSpace Finset
open scoped Topology

namespace UV.Pushforward

section RealPath
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The finite series log(1+n), evaluated on the path t ↦ 1+t n. -/
def nilpotentLogPath (n : A) (N : ℕ) (t : ℝ) : A :=
  ∑ k ∈ range N, (((-1 : ℝ)^k / (k+1)) * t^(k+1)) • n^(k+1)

omit [CompleteSpace A] in
private theorem log_path_derivative (n : A) (N : ℕ) (t : ℝ) :
    HasDerivAt (nilpotentLogPath n N) ((∑ k ∈ range N, ((-t) • n)^k) * n) t := by
  have h (k : ℕ) : HasDerivAt
      (fun u : ℝ => (((-1 : ℝ)^k / (k+1)) * u^(k+1)) • n^(k+1)) (((-t) • n)^k * n) t := by
    have hd := ((((hasDerivAt_id t).pow (k+1)).const_mul ((-1 : ℝ)^k/(k+1))).smul_const (n^(k+1)))
    convert hd using 1
    simp only [smul_pow,smul_mul_assoc,←pow_succ, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, id_eq,mul_one]
    congr 1
    rw [show -t = (-1 : ℝ)*t by ring,mul_pow]
    field_simp
  rw [sum_mul]
  apply (HasDerivAt.sum (u := range N) fun k _ => h k).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun u => by simp [nilpotentLogPath,Finset.sum_apply]

/-- Exponentiating the polynomial gives 1+n for every nilpotence order,
without a small-norm condition. The geometric sum is the exact logarithmic
derivative along the path. -/
theorem exp_nilpotent_log_path {n : A} {N : ℕ} (hn : n^N=0) :
    exp ℝ (nilpotentLogPath n N 1) = 1+n := by
  let L := nilpotentLogPath n N
  let K (t : ℝ) := ∑ k ∈ range N, ((-t) • n)^k
  let P (t : ℝ) := 1 + t • n
  have hK (t : ℝ) : K t * P t = 1 := by
    have he := geom_sum_mul_neg ((-t) • n) N
    have hp : ((-t) • n)^N = 0 := by rw [smul_pow,hn,smul_zero]
    rw [hp,sub_zero,neg_smul,sub_neg_eq_add] at he
    simpa only [K,P,neg_smul] using he
  let H (t : ℝ) := exp ℝ (-L t) * P t
  have hder (t : ℝ) : HasDerivAt H 0 t := by
    have hL : HasDerivAt L (K t*n) t := log_path_derivative n N t
    have he := (hasFDerivAt_exp (𝕂 := ℝ) (x := -L t)).comp_hasDerivAt t hL.neg
    have hP : HasDerivAt P n t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const n).const_add (1:A))
    apply (he.mul hP).congr_deriv
    change (exp ℝ (-L t) * -(K t*n)) * P t + exp ℝ (-L t) * n = 0
    linear_combination -(exp ℝ (-L t) * n) * hK t
  have flat := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
    (fun t => (hder t).deriv) 1 0
  change exp ℝ (-L 1) * (1 + (1:ℝ) • n) = exp ℝ (-L 0) * (1 + (0:ℝ) • n) at flat
  have hzero : L 0 = 0 := by simp [L,nilpotentLogPath]
  simp only [hzero,neg_zero,exp_zero,one_smul,zero_smul,add_zero,mul_one] at flat
  calc
    _ = exp ℝ (L 1) * (exp ℝ (-L 1) * (1+n)) := by rw [flat,mul_one]
    _ = _ := by rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]

end RealPath

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A nonzero complex scalar body and any nilpotent even correction have
an explicit exponential preimage. A logarithm of the body supplies the
constant term, and a finite polynomial supplies the nilpotent terms. -/
theorem complex_body_exp_preimage {c : ℂ} (hc : c ≠ 0)
    {n : A} {N : ℕ} (hn : n^N=0) :
    exp ℝ (algebraMap ℂ A (Complex.log c) +
      nilpotentLogPath (algebraMap ℂ A c⁻¹ * n) N 1) = algebraMap ℂ A c + n := by
  have hn' : (algebraMap ℂ A c⁻¹ * n)^N = 0 := by rw [mul_pow,hn,mul_zero]
  have hbody : exp ℝ (algebraMap ℂ A (Complex.log c)) = algebraMap ℂ A c := by
    rw [exp_eq_exp ℝ ℂ A,←map_exp ℂ (algebraMap ℂ A) (continuous_algebraMap _ _),
      ←Complex.exp_eq_exp_ℂ,Complex.exp_log hc]
  rw [exp_add,hbody,exp_nilpotent_log_path hn',mul_add,mul_one,←mul_assoc,←map_mul,
    mul_inv_cancel₀ hc,map_one,one_mul]

/-- The local negative-log branch required by the pushforward Hessian follows
from the nonzero complex body and nilpotence alone. -/
theorem complex_body_negative_log_chart {c : ℂ} (hc : c ≠ 0)
    {n : A} (hn : IsNilpotent n) :
    ∃ ℓ : A → A, ∀ᶠ a in 𝓝 (algebraMap ℂ A c + n),
      DifferentiableAt ℝ ℓ a ∧ exp ℝ (-ℓ a) = a := by
  obtain ⟨N,hN⟩ := hn
  obtain ⟨ℓ,_,hℓ⟩ := exists_negative_log_chart
    (algebraMap ℂ A (Complex.log c) + nilpotentLogPath (algebraMap ℂ A c⁻¹*n) N 1)
  rw [complex_body_exp_preimage hc hN] at hℓ
  exact ⟨ℓ,hℓ⟩

end UV.Pushforward
