import UV.ZeroVacuumRate
import UV.ZeroJetIntegral
import UV.WilsonChargeProbeBlock

/-! One sample-polynomial majorant for all compressions of an affine
trace-kernel family. In particular, the extra probe rows and columns
do not grow with the number of retained modes. -/

noncomputable section
open UV.WilsonCharge UV.BoundedHop
open scoped ContDiff
namespace UV.ChargeGrowth

variable {E G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem linear_derivative (L : E →L[ℝ] G) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (L ∘ f) = fun t => L (iteratedDeriv n f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact funext fun t =>
      (L.hasFDerivAt.comp_hasDerivAt t (diff_at_order hf n t).hasDerivAt).deriv

theorem affine_estimate {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] G) (w : G)
    (t : ℝ) {D : ℕ → ℝ} {M : ℝ} (hm : 1 ≤ M)
    (h : ∀ n : ℕ, ‖iteratedDeriv n f t‖ ≤ D n * M^n) (n : ℕ) :
    ‖iteratedDeriv n (fun u => w + L (f u)) t‖ ≤ (‖w‖ + ‖L‖ * D n) * M^n := by
  have hl := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h n) (norm_nonneg _))
  rw [add_mul,mul_assoc]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero,pow_zero,mul_one] at hl ⊢
    exact (norm_add_le _ _).trans (add_le_add le_rfl hl)
  | succ n =>
    rw [iteratedDeriv_const_add (Nat.succ_pos _)]
    change ‖iteratedDeriv (n+1) (L ∘ f) t‖ ≤ _
    rw [linear_derivative L hf]
    exact le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) (pow_nonneg
      (zero_le_one.trans hm) _)) hl

variable {I : Type} [DecidableEq I] {W : X → ℝ} {f : X → ℝ → E}

theorem affine_cut_rate (L : E →L[ℝ] TraceKernel I) (w : TraceKernel I)
    (hw : ∀ x, 1 ≤ W x) (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (D : ℕ → ℝ) (hd : ∀ n, 0 ≤ D n)
    (h : ∀ x n t, ‖iteratedDeriv n (f x) t‖ ≤ D n * W x ^ n) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset I) x t,
      ‖iteratedDeriv l (fun u => restoredCut s (w + L (f x u))) t‖ ≤ C * W x ^ (l*l) := by
  let B := fun n => ‖w‖ + ‖L‖ * D n
  have hb (n) : 0 ≤ B n :=
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hd n))
  have hc : 0 ≤ responseConstant (B 0) l := by unfold responseConstant; positivity
  have hn : 0 ≤ markScale B l :=
    add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => hb _))
  refine ⟨responseConstant (B 0) l * markScale B l ^ l,
    mul_nonneg hc (pow_nonneg hn _), fun s x t => ?_⟩
  let g := fun u => w + L (f x u)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (L.contDiff.comp (hf x))
  have hg' (n) : ‖iteratedDeriv n g t‖ ≤ B n * W x ^ n :=
    affine_estimate (hf x) L w t (hw x) (fun n => h x n t) n
  have hr := (real_charge_cauchy_bound hg t l hg').1 s
  simp only [pow_zero,mul_one] at hr
  have hm : 0 ≤ markScale (fun k => B k * W x ^ k) l :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (hb _)
      (pow_nonneg (zero_le_one.trans (hw x)) _))
  exact hr.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm (mark_scale_rate B hb (hw x) l) l) hc).trans_eq (by
      rw [mul_pow,mul_assoc,pow_mul]))

end UV.ChargeGrowth