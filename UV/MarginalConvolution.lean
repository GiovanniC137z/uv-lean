import UV.MarginalConvolutionStep
import Mathlib.MeasureTheory.Integral.Prod

/-! An arbitrary finite number of marginal factors. Measurability
and absolute convergence at every intermediate value are included. -/
noncomputable section
open Set Real MeasureTheory
namespace UV.Marginal

def Fits (g : ℝ → ℝ) (n : ℕ) :=
  Measurable g ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ x, a*profile n x ≤ g x ∧ g x ≤ b*profile n x

def mix (g d : ℝ → ℝ) (s : ℝ) := ∫ x, g x*d (s-x)

theorem fits_f : Fits f 0 := by
  refine ⟨by unfold f size; fun_prop,1,1,zero_lt_one,zero_lt_one,?_⟩
  intro x
  simp [profile,f]

theorem Fits.pos {g : ℝ → ℝ} {n : ℕ} (h : Fits g n) (x : ℝ) : 0 < g x := by
  obtain ⟨_,a,_,ha,_,b⟩ := h
  exact (mul_pos ha (profile_pos _ _)).trans_le (b x).1

theorem convolution {g d : ℝ → ℝ} {n : ℕ} (h : Fits g 0) (j : Fits d n) :
    Fits (mix g d) (n+1) ∧ ∀ s : ℝ, Integrable (fun x => g x*d (s-x)) := by
  obtain ⟨hg,a,b,ha,hb,v⟩ := h
  obtain ⟨hd,u,w,hu,hw,y⟩ := j
  have gpos (x : ℝ) : 0 < g x := (mul_pos ha (profile_pos _ _)).trans_le (v x).1
  have dpos (x : ℝ) : 0 < d x := (mul_pos hu (profile_pos _ _)).trans_le (y x).1
  have l (s x : ℝ) : a*u*step n s x ≤ g x*d (s-x) := by
    rw [step,mul_mul_mul_comm,show f x = profile 0 x by simp [f,profile]]
    exact mul_le_mul (v x).1 (y _).1 (mul_nonneg hu.le (profile_pos _ _).le) (gpos _).le
  have m (s x : ℝ) : g x*d (s-x) ≤ b*w*step n s x := by
    rw [step,mul_mul_mul_comm b w,show f x = profile 0 x by simp [f,profile]]
    exact mul_le_mul (v x).2 (y _).2 (dpos _).le (mul_nonneg hb.le (profile_pos _ _).le)
  have hi (s : ℝ) : Integrable (fun x => g x*d (s-x)) := by
    refine ((integral_step_upper n s).1.const_mul (b*w)).mono' (by fun_prop) ?_
    exact .of_forall fun x => (norm_of_nonneg (mul_pos (gpos x) (dpos _)).le).trans_le (m s x)
  have hm : Measurable (mix g d) := by
    exact (StronglyMeasurable.integral_prod_right' (f:=fun z : ℝ × ℝ => g z.2 * d (z.1-z.2))
      (by apply Measurable.stronglyMeasurable; fun_prop)).measurable
  refine ⟨⟨hm,a*u*(4*2^n)⁻¹,b*w*(20*cost n),by positivity,by have := cost_pos n; positivity,?_⟩,hi⟩
  intro s
  have t := integral_step_upper n s
  have ll := integral_mono (t.1.const_mul (a*u)) (hi s) (l s)
  have mm := integral_mono (hi s) (t.1.const_mul (b*w)) (m s)
  rw [integral_const_mul] at ll mm
  rw [mul_assoc (a*u),mul_assoc (b*w)]
  exact ⟨(mul_le_mul_of_nonneg_left (integral_step_lower n s) (by positivity)).trans ll,
    mm.trans (mul_le_mul_of_nonneg_left t.2 (by positivity))⟩

/-- Index n denotes n+1 factors. -/
def folded : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => mix f (folded n)

theorem fold_bounds (n : ℕ) : Fits (folded n) n := by
  induction n with
  | zero => exact fits_f
  | succ n ih => exact (convolution fits_f ih).1

theorem fold_absolute (n : ℕ) (s : ℝ) :
    Integrable (fun x => f x * folded n (s-x)) :=
  (convolution fits_f (fold_bounds n)).2 s

end UV.Marginal
