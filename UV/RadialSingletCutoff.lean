import UV.FurtherCurvatureShell
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The four-dimensional base lattice at the critical cyclic exponent.
All momenta of the cube enter the sum, including its zero mode. -/

noncomputable section
open Real UV.FurtherCurvatureShell UV.RevisionCurvatureDeterminant
namespace UV.RadialSinglet

def criticalWeight (c : ℝ) (k : TorusMode) : ℝ := 1 / (1 + c * latticeFrequency k ^ 2)^2

theorem cycle_shell_card (n : ℕ) :
    ((modeShell n).card : ℝ) = 64 * ((n : ℝ)+1)^3 + 16 * ((n : ℝ)+1) := by
  have h := Finset.card_sdiff_add_card_eq_card (modeBox_mono (Nat.le_succ n))
  change (modeShell n).card + (modeBox n).card = (modeBox (n+1)).card at h
  rw [modeBox_card, modeBox_card] at h
  have hr := congrArg (fun m : ℕ => (m : ℝ)) h
  push_cast at hr
  linarith only [hr]

/-- The critical reciprocal-square resolvent has one harmonic term per
shell up to explicit, cutoff-independent constants. -/
theorem critical_shell_bounds {c : ℝ} (hc : 0 < c) (n : ℕ) :
    64 / (1+4*c)^2 / (n+1 : ℝ) ≤ ∑ k ∈ modeShell n, criticalWeight c k ∧
    ∑ k ∈ modeShell n, criticalWeight c k ≤ 80 / c^2 / (n+1 : ℝ) := by
  let t : ℝ := n+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht' : 0 < t := by linarith
  have hbig : 0 < 1+4*c := by positivity
  have hb (k : TorusMode) (hk : k ∈ modeShell n) :
      1/((1+4*c)*t^2)^2 ≤ criticalWeight c k ∧ criticalWeight c k ≤ 1/(c*t^2)^2 := by
    have hh : (latticeHeight k : ℝ) = t := by rw [mem_modeShell.mp hk]; push_cast; rfl
    have hl := latticeHeight_le_latticeFrequency k
    have hu := latticeFrequency_le_twice_height k
    rw [hh] at hl hu
    have low := mul_le_mul_of_nonneg_left (sq_le_sq₀ ht'.le (ht'.le.trans hl) |>.mpr hl) hc.le
    have high := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (ht'.le.trans hl) (by positivity)).mpr hu) hc.le
    unfold criticalWeight
    constructor <;> apply one_div_le_one_div_of_le (by positivity) <;>
      apply pow_le_pow_left₀ (by positivity)
    · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) ht]
    · linarith
  have lo := Finset.sum_le_sum (fun k hk => (hb k hk).1)
  have hi := Finset.sum_le_sum (fun k hk => (hb k hk).2)
  simp only [Finset.sum_const,nsmul_eq_mul,cycle_shell_card] at lo hi
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply le_trans _ lo
    change _ ≤ (64*t^3+16*t)*(1/((1+4*c)*t^2)^2)
    field_simp
    nlinarith
  · apply hi.trans
    change (64*t^3+16*t)*(1/(c*t^2)^2) ≤ 80/c^2/t
    field_simp
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) ht,
      mul_nonneg (show 0 ≤ t^2-1 by nlinarith [sq_nonneg (t-1)]) ht'.le]

/-- Sharp logarithmic growth of the full cube sum, relative to its
zero-mode contribution, at j(d−2)=2. -/
theorem critical_cube_log_bounds {c : ℝ} (hc : 0 < c) (N : ℕ) :
    64/(1+4*c)^2 * log (N+1 : ℝ) ≤
        (∑ k ∈ modeBox N, criticalWeight c k) - (∑ k ∈ modeBox 0, criticalWeight c k) ∧
    (∑ k ∈ modeBox N, criticalWeight c k) - (∑ k ∈ modeBox 0, criticalWeight c k) ≤
        80/c^2 * (1 + log (N : ℝ)) := by
  let S := fun n => ∑ k ∈ modeBox n, criticalWeight c k
  let a := 64/(1+4*c)^2
  let b := 80/c^2
  have h (n : ℕ) : a*(harmonic n : ℝ) ≤ S n - S 0 ∧ S n - S 0 ≤ b*(harmonic n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := Finset.sum_sdiff (f := criticalWeight c) (modeBox_mono (Nat.le_succ n))
      change (∑ k ∈ modeShell n, criticalWeight c k) + S n = S (n+1) at hs
      obtain ⟨hl,hu⟩ := critical_shell_bounds hc n
      change a / (n+1 : ℝ) ≤ _ at hl
      change _ ≤ b / (n+1 : ℝ) at hu
      rw [harmonic_succ]
      push_cast
      simp only [mul_add,←div_eq_mul_inv]
      constructor <;> linarith [ih.1,ih.2]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  exact ⟨(mul_le_mul_of_nonneg_left (by exact_mod_cast log_add_one_le_harmonic N) ha).trans (h N).1,
    (h N).2.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hb)⟩

end UV.RadialSinglet
