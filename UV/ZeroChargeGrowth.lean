import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Polynomial bounds on the real charge axis. A common sample norm W
controls all orders, with a separate polynomial degree at each order.
Products keep their order, including products of propagators. -/

noncomputable section
open scoped ContDiff
namespace UV.ChargeGrowth

variable {X E : Type} [NormedRing E] {W : X → ℝ} {f g : X → ℝ → E}

def Rate (W : X → ℝ) (f : X → ℝ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x t, ‖f x t‖ ≤ C * W x ^ k

theorem bounded_rate {C : ℝ} (hc : ∀ x t, ‖f x t‖ ≤ C) : Rate W f := by
  refine ⟨|C|,abs_nonneg _,0,fun x t => ?_⟩
  rw [pow_zero,mul_one]
  exact (hc x t).trans (le_abs_self _)

theorem rate_add (hw : ∀ x, 1 ≤ W x) (hf : Rate W f) (hg : Rate W g) :
    Rate W (fun x t => f x t + g x t) := by
  obtain ⟨C,hc,k,h⟩ := hf
  obtain ⟨D,hd,l,j⟩ := hg
  refine ⟨C+D,add_nonneg hc hd,k+l,fun x t => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((h x t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw x) (Nat.le_add_right k l)) hc))
    ((j x t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw x) (Nat.le_add_left l k)) hd)))

theorem rate_neg (hf : Rate W f) : Rate W (fun x t => -f x t) := by
  simpa only [Rate,norm_neg] using hf

theorem rate_mul (hf : Rate W f) (hg : Rate W g) :
    Rate W (fun x t => f x t * g x t) := by
  obtain ⟨C,hc,k,h⟩ := hf
  obtain ⟨D,hd,l,j⟩ := hg
  refine ⟨C*D,mul_nonneg hc hd,k+l,fun x t => ?_⟩
  refine (norm_mul_le _ _).trans ((mul_le_mul (h x t) (j x t)
    (norm_nonneg _) ((norm_nonneg _).trans (h x t))).trans_eq ?_)
  rw [pow_add]
  ring

variable [NormedAlgebra ℝ E]

structure Jets (W : X → ℝ) (f : X → ℝ → E) : Prop where
  smooth : ∀ x, ContDiff ℝ ∞ (f x)
  bound : ∀ n : ℕ, Rate W (fun x => iteratedDeriv n (f x))

theorem diff_at_order {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ → V}
    (hu : ContDiff ℝ ∞ u) (n : ℕ) : Differentiable ℝ (iteratedDeriv n u) :=
  hu.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))

theorem jets_next (hf : Jets W f) : Jets W (fun x => deriv (f x)) := by
  constructor
  · intro x
    apply contDiff_of_differentiable_iteratedDeriv
    intro n _
    rw [← iteratedDeriv_succ']
    exact diff_at_order (hf.smooth x) _
  · intro n
    simpa only [iteratedDeriv_succ'] using hf.bound (n+1)

theorem rate_sum_order (hw : ∀ x, 1 ≤ W x)
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hg : ∀ x, ContDiff ℝ ∞ (g x)) (n : ℕ)
    (ha : Rate W (fun x => iteratedDeriv n (f x)))
    (hb : Rate W (fun x => iteratedDeriv n (g x))) :
    Rate W (fun x => iteratedDeriv n (fun t => f x t + g x t)) := by
  have he (x : X) : iteratedDeriv n (fun t => f x t + g x t) =
      (fun t => iteratedDeriv n (f x) t + iteratedDeriv n (g x) t) :=
    funext fun _ => iteratedDeriv_add (contDiff_infty.mp (hf x) n).contDiffAt
      (contDiff_infty.mp (hg x) n).contDiffAt
  simp_rw [he]
  exact rate_add hw ha hb

theorem jets_add (hw : ∀ x, 1 ≤ W x) (hf : Jets W f) (hg : Jets W g) :
    Jets W (fun x t => f x t + g x t) :=
  ⟨fun x => (hf.smooth x).add (hg.smooth x),
    fun n => rate_sum_order hw hf.smooth hg.smooth n (hf.bound n) (hg.bound n)⟩

theorem jets_mul (hw : ∀ x, 1 ≤ W x) (hf : Jets W f) (hg : Jets W g) :
    Jets W (fun x t => f x t * g x t) := by
  refine ⟨fun x => (hf.smooth x).mul (hg.smooth x),?_⟩
  intro n
  induction n generalizing f g with
  | zero =>
    simpa only [iteratedDeriv_zero] using rate_mul (hf.bound 0) (hg.bound 0)
  | succ n ih =>
    have he (x : X) : deriv (fun t => f x t * g x t) =
        (fun t => deriv (f x) t * g x t + f x t * deriv (g x) t) :=
      funext fun t => deriv_fun_mul (((contDiff_infty.mp (hf.smooth x)) 1).differentiable le_rfl t)
        (((contDiff_infty.mp (hg.smooth x)) 1).differentiable le_rfl t)
    simp_rw [iteratedDeriv_succ',he]
    exact rate_sum_order hw (fun x => ((jets_next hf).smooth x).mul (hg.smooth x))
      (fun x => (hf.smooth x).mul ((jets_next hg).smooth x)) n
      (ih (jets_next hf) hg) (ih hf (jets_next hg))

theorem jets_const (W : X → ℝ) (v : E) : Jets W (fun _ _ => v) := by
  refine ⟨fun _ => contDiff_const,?_⟩
  intro n
  induction n generalizing v with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact bounded_rate (C:=‖v‖) fun _ _ => le_rfl
  | succ n ih =>
    have he : deriv (fun _ : ℝ => v) = fun _ => 0 := funext fun t => deriv_const t v
    simpa only [iteratedDeriv_succ',he] using ih 0

end UV.ChargeGrowth