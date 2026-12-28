import UV.ZeroStableProbe

/-! Convergence of real-axis derivatives from uniform
directional bounds and pointwise convergence of the observable. -/

noncomputable section
open Filter UV.ChargeGrowth
open scoped ContDiff Topology
namespace UV.PhysicalShift

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stable_jets {l : Filter J} (f : J → ℝ → E) (g : ℝ → E)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hg : ContDiff ℝ ∞ g)
    (M : ℕ → ℝ)
    (hb : ∀ j n t, ‖iteratedDeriv n (f j) t‖ ≤ M n)
    (hc : ∀ n t, ‖iteratedDeriv n g t‖ ≤ M n)
    (h : ∀ t, Tendsto (fun j => f j t) l (𝓝 (g t))) (n : ℕ) (t : ℝ) :
    Tendsto (fun j => iteratedDeriv n (f j) t) l (𝓝 (iteratedDeriv n g t)) := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using h t
  | succ n ih =>
    have hp := (norm_nonneg _).trans (hc (n+2) 0)
    have hs (a : ℝ → E) (ha : ContDiff ℝ ∞ a)
        (hh : ∀ x, ‖iteratedDeriv (n+2) a x‖ ≤ M (n+2)) (x r : ℝ) (hr : 0 < r) :
        ‖secant (iteratedDeriv n a) x r - deriv (iteratedDeriv n a) x‖ ≤ M (n+2)*r := by
      have hd := diff_at_order ha (n+1)
      rw [iteratedDeriv_succ] at hd
      simp only [iteratedDeriv_succ] at hh
      exact secant_error _ (diff_at_order ha n) hd hp hh x hr
    simp only [iteratedDeriv_succ]
    exact stable_deriv _ _ hp (fun j => hs _ (hf j) (hb j _)) (hs _ hg (hc _)) ih t

end UV.PhysicalShift