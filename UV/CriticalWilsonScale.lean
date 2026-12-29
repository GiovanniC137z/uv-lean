import UV.CriticalWilsonStructure
import UV.ZeroChargeGrowth

/-! Charge derivative scales for possibly noncommuting products. The extra prefactor may contain a determinant and the estimate can hold on a shrinking charge window. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

variable {X E:Type} [NormedRing E] [NormedAlgebra ℝ E]

def Price (s w:X→ℝ) (u:X→Set ℝ) (f:X→ℝ→E) (n:ℕ): Prop:=
  ∃ C:ℝ,0≤C ∧ ∀ x t,t∈u x → ‖iteratedDeriv n (f x) t‖≤C*w x*(s x)^n

variable {s p q:X→ℝ} {u:X→Set ℝ} {f g:X→ℝ→E} {n:ℕ}

theorem Price.add (hf:∀ x,ContDiff ℝ ∞ (f x)) (hg:∀ x,ContDiff ℝ ∞ (g x))
    (a:Price s p u f n) (b:Price s p u g n):Price s p u (fun x t=>f x t+g x t) n:=by
  obtain ⟨C,hC,h⟩:=a
  obtain ⟨D,hD,k⟩:=b
  refine ⟨C+D,add_nonneg hC hD,fun x t ht=>?_⟩
  change ‖iteratedDeriv n (f x + g x) t‖≤_
  rw [iteratedDeriv_add (contDiff_infty.mp (hf x) n).contDiffAt
    (contDiff_infty.mp (hg x) n).contDiffAt,add_mul,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h x t ht) (k x t ht))

theorem Price.next (a:Price s p u f (n+1)):Price s (fun x=>p x*s x) u (fun x=>deriv (f x)) n:=by
  obtain ⟨C,hC,h⟩:=a
  refine ⟨C,hC,fun x t ht=>?_⟩
  rw [←iteratedDeriv_succ']
  exact (h x t ht).trans_eq (by ring)

theorem Price.back (a:Price s (fun x=>p x*s x) u (fun x=>deriv (f x)) n):Price s p u f (n+1):=by
  obtain ⟨C,hC,h⟩:=a
  refine ⟨C,hC,fun x t ht=>?_⟩
  rw [iteratedDeriv_succ']
  exact (h x t ht).trans_eq (by ring)

theorem smooth_deriv {a:ℝ→E} (d:ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (deriv a):=by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [←iteratedDeriv_succ']
  exact UV.ChargeGrowth.diff_at_order d _

theorem price_mul (hf:∀ x,ContDiff ℝ ∞ (f x)) (hg:∀ x,ContDiff ℝ ∞ (g x))
    (a:∀ k≤n,Price s p u f k) (b:∀ k≤n,Price s q u g k):
    Price s (fun x=>p x*q x) u (fun x t=>f x t*g x t) n:=by
  induction n generalizing f g p q with
  | zero =>
    obtain ⟨C,hC,h⟩:=a 0 le_rfl
    obtain ⟨D,hD,k⟩:=b 0 le_rfl
    refine ⟨C*D,mul_nonneg hC hD,fun x t ht=>?_⟩
    simp only [iteratedDeriv_zero,pow_zero,mul_one] at h k ⊢
    exact (norm_mul_le ..).trans ((mul_le_mul (h x t ht) (k x t ht)
      (norm_nonneg _) ((norm_nonneg _).trans (h x t ht))).trans_eq (by ring))
  | succ n ih =>
    apply Price.back
    have ef (x:X):ContDiff ℝ ∞ (deriv (f x)):=smooth_deriv (hf x)
    have eg (x:X):ContDiff ℝ ∞ (deriv (g x)):=smooth_deriv (hg x)
    have h (x:X): deriv (fun t=> f x t*g x t) =
        fun t=>deriv (f x) t*g x t+f x t*deriv (g x) t:=
      funext fun t=>deriv_fun_mul ((hf x).differentiable (by simp) t)
        ((hg x).differentiable (by simp) t)
    simp_rw [h]
    apply Price.add (fun x=>(ef x).mul (hg x)) (fun x=>(hf x).mul (eg x))
    · simp_rw [show (fun x=>p x*q x*s x)=(fun x=>p x*s x*q x) by funext x;ring]
      exact ih ef hg (fun k hk=>(a (k+1) (by omega)).next) (fun k hk=>b k (by omega))
    · simp_rw [show (fun x=>p x*q x*s x)=(fun x=>p x*(q x*s x)) by funext x;ring]
      exact ih hf eg (fun k hk=>a k (by omega)) (fun k hk=>(b (k+1) (by omega)).next)


end UV.CriticalWilson
