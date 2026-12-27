import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Finite differences of operator-valued marked lines. A common bound
for derivatives through order n controls the nth forward difference.
Products retain their order, even for noncommuting spin matrices. -/

noncomputable section
open Set
namespace UV.RayDifference

def window := Ioo (-1 : ℝ) 5

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Good : ℕ → (ℝ → E) → ℝ → Prop
  | 0, f, A => ∀ t ∈ window, ‖f t‖ ≤ A
  | n+1, f, A => (∀ t ∈ window, ‖f t‖ ≤ A) ∧
      ∃ g, (∀ t ∈ window, HasDerivAt f (g t) t) ∧ Good n g A

variable {n : ℕ} {f g : ℝ → E} {A B : ℝ}

theorem value (h : Good n f A) (t : ℝ) (ht : t ∈ window) : ‖f t‖ ≤ A := by
  cases n with
  | zero => exact h t ht
  | succ _ => exact h.1 t ht

theorem nonneg (h : Good n f A) : 0 ≤ A :=
  (norm_nonneg _).trans (value h 0 (by norm_num [window]))

theorem truncate (h : Good (n + 1) f A) : Good n f A := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨hb,g,hg,h'⟩ := h
    exact ⟨hb,g,hg,ih h'⟩

theorem relax (h : Good n f A) (hab : A ≤ B) : Good n f B := by
  induction n generalizing f with
  | zero => exact fun t ht => (h t ht).trans hab
  | succ n ih =>
    obtain ⟨hb,g,hg,h'⟩ := h
    exact ⟨fun t ht => (hb t ht).trans hab, g, hg, ih h'⟩

theorem constant (n : ℕ) (x : E) (hx : ‖x‖ ≤ A) : Good n (fun _ => x) A := by
  induction n generalizing x with
  | zero => exact fun _ _ => hx
  | succ n ih =>
    refine ⟨fun _ _ => hx, fun _ => 0, fun t _ => hasDerivAt_const t x, ih 0 ?_⟩
    rw [norm_zero]
    exact (norm_nonneg _).trans hx

theorem add (hf : Good n f A) (hg : Good n g B) :
    Good n (fun t => f t + g t) (A + B) := by
  induction n generalizing f g with
  | zero => exact fun t ht => (norm_add_le ..).trans (add_le_add (hf t ht) (hg t ht))
  | succ n ih =>
    obtain ⟨ha,f',df,hf'⟩ := hf
    obtain ⟨hb,g',dg,hg'⟩ := hg
    exact ⟨fun t ht => (norm_add_le ..).trans (add_le_add (ha t ht) (hb t ht)),
      fun t => f' t + g' t, fun t ht => (df t ht).fun_add (dg t ht), ih hf' hg'⟩

theorem sub (hf : Good n f A) (hg : Good n g B) :
    Good n (fun t => f t - g t) (A + B) := by
  induction n generalizing f g with
  | zero => exact fun t ht => (norm_sub_le ..).trans (add_le_add (hf t ht) (hg t ht))
  | succ n ih =>
    obtain ⟨ha,f',df,hf'⟩ := hf
    obtain ⟨hb,g',dg,hg'⟩ := hg
    exact ⟨fun t ht => (norm_sub_le ..).trans (add_le_add (ha t ht) (hb t ht)),
      fun t => f' t - g' t, fun t ht => (df t ht).fun_sub (dg t ht), ih hf' hg'⟩

theorem post (hf : Good n f A) (L : E →L[ℝ] F) :
    Good n (fun t => L (f t)) (‖L‖ * A) := by
  induction n generalizing f with
  | zero =>
    exact fun t ht => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _))
  | succ n ih =>
    obtain ⟨ha,f',df,hf'⟩ := hf
    exact ⟨fun t ht => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ha t ht) (norm_nonneg _)),
      fun t => L (f' t), fun t ht => L.hasFDerivAt.comp_hasDerivAt t (df t ht), ih hf'⟩

theorem mul {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]
    {u v : ℝ → S} (hu : Good n u A) (hv : Good n v B) :
    Good n (fun t => u t * v t) (2 ^ n * A * B) := by
  have ha := nonneg hu
  have hb := nonneg hv
  induction n generalizing u v with
  | zero =>
    simp only [pow_zero, one_mul]
    exact fun t ht => (norm_mul_le ..).trans
      (mul_le_mul (hu t ht) (hv t ht) (norm_nonneg _) ha)
  | succ n ih =>
    have h₁ := truncate hu
    have h₂ := truncate hv
    obtain ⟨hbu,u',du,hu'⟩ := hu
    obtain ⟨hbv,v',dv,hv'⟩ := hv
    refine ⟨fun t ht => (norm_mul_le ..).trans
      ((mul_le_mul (hbu t ht) (hbv t ht) (norm_nonneg _) ha).trans ?_),
      fun t => u' t * v t + u t * v', fun t ht => (du t ht).fun_mul (dv t ht), ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))) hb
    · exact relax (add (ih hu' h₂) (ih h₁ hv')) (by rw [pow_succ]; exact le_of_eq (by ring))

def diff (h : ℝ) : ℕ → (ℝ → E) → ℝ → E
  | 0, f, t => f t
  | n+1, f, t => diff h n f (t + h) - diff h n f t

theorem diff_deriv (hd : ∀ s ∈ window, HasDerivAt f (g s) s)
    (n : ℕ) {t h : ℝ} (hh : 0 ≤ h) (ht : -1 < t) (he : t + n * h < 5) :
    HasDerivAt (diff h n f) (diff h n g t) t := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at he
    exact hd t ⟨ht,he⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    have ha := ih (t := t + h) (by linarith) (by linarith)
    have hb := ih (t := t) ht (by linarith)
    have hc : HasDerivAt (fun s => diff h n f (s + h)) (diff h n g (t + h)) t := by
      simpa only [Function.comp_def, one_smul] using
        ha.scomp t ((hasDerivAt_id' t).add_const h)
    exact hc.fun_sub hb

theorem diff_le (hf : Good n f A) {t h : ℝ} (hh : 0 ≤ h)
    (ht : -1 < t) (he : t + n * h < 5) : ‖diff h n f t‖ ≤ A * h ^ n := by
  induction n generalizing f t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at he
    rw [pow_zero, mul_one]
    exact hf t ⟨ht,he⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    obtain ⟨_,g,hd,hg⟩ := hf
    have hleft (x : ℝ) (hx : x ∈ Icc t (t + h)) : -1 < x := ht.trans_le hx.1
    have hright (x : ℝ) (hx : x ∈ Icc t (t + h)) : x + n * h < 5 := by linarith [hx.2]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := diff h n f) (f' := diff h n g) (C := A * h ^ n)
      (fun x hx => (diff_deriv hd n hh (hleft x hx) (hright x hx)).hasDerivWithinAt)
      (fun x hx => ih hg (hleft x hx) (hright x hx))
      (convex_Icc t (t + h)) (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith))
    rw [add_sub_cancel_left, Real.norm_of_nonneg hh, mul_assoc, ← pow_succ] at hm
    exact hm

theorem four_samples {φ : ℝ → ℝ} (hf : Good 3 φ A) {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) :
    |φ h - 3 * φ (2 * h) + 3 * φ (3 * h) - φ (4 * h)| ≤ A * h ^ 3 := by
  have hd := diff_le hf (t := h) hh (by linarith) (by norm_num; linarith)
  have he : φ h - 3 * φ (2 * h) + 3 * φ (3 * h) - φ (4 * h) = -diff h 3 φ h := by
    simp only [diff]
    rw [show h + h = 2 * h by ring, show 2 * h + h = 3 * h by ring,
      show 3 * h + h = 4 * h by ring]
    ring
  rw [he, abs_neg, ← Real.norm_eq_abs]
  exact hd

end UV.RayDifference
