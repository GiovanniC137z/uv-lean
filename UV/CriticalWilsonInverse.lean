import UV.CriticalWilsonScale

/-! The inverse differentiation identity gives a uniform cost at all finite orders without commuting the inverse through a mark. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

variable {X E:Type} [NormedRing E] [NormedAlgebra ℝ E]

theorem inverse_scale {s:X→ℝ} {R A:X→ℝ→E}
    (hr:∀ x, ContDiff ℝ ∞ (R x)) (ha:∀ x, ContDiff ℝ ∞ (A x))
    (u:∀ x t,HasDerivAt (R x) (-(R x t * deriv (A x) t * R x t)) t)
    (b:∃ C:ℝ,0≤C ∧ ∀ x t, ‖R x t‖≤C)
    (h:∀ k:ℕ,0<k → Price s (fun _=>1) (fun _=>univ) A k)
    (n:ℕ):Price s (fun _=>1) (fun _=>univ) R n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>simpa [Price] using b
    | succ n=>
      apply Price.back
      have hd (x:X) : deriv (R x)=(fun t=> -(R x t * deriv (A x) t * R x t)):=
        funext fun t=>(u x t).deriv
      have dA (x:X):ContDiff ℝ ∞ (deriv (A x)):=smooth_deriv (ha x)
      have U (k:ℕ) (hk:k≤n): Price s (fun _=>1) (fun _=>univ) R k:=ih k (Nat.lt_succ_of_le hk)
      have B (k:ℕ) (hk:k≤n):Price s (fun x=>1*(1*s x)) (fun _=>univ)
          (fun x t=>R x t * deriv (A x) t) k:=price_mul hr dA
        (fun l hl=>U l (by omega)) (fun l _=>(h (l+1) (by omega)).next)
      have W:=price_mul (n:=n) (fun x=>(hr x).mul (dA x)) hr B U
      obtain ⟨c,hc,w⟩:=W
      refine ⟨c,hc,fun x t ht=>?_⟩
      change ‖iteratedDeriv n (deriv (R x)) t‖ ≤ _
      rw [hd]
      let f:=fun t=>R x t * deriv (A x) t * R x t
      have df:ContDiff ℝ ∞ f:=((hr x).mul (dA x)).mul (hr x)
      have he:iteratedDeriv n (fun t=> -f t) t =
          -iteratedDeriv n f t:=by
        exact congrFun (jet_apply df (-(ContinuousLinearMap.id ℝ E)) n) t
      change ‖iteratedDeriv n (fun t=> -f t) t‖≤_
      rw [he,norm_neg]
      simpa only [one_mul,mul_one] using w x t ht


end UV.CriticalWilson
