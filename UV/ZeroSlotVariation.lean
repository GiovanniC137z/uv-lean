import UV.SoftTorusPhotonLimit

/-! Finite differences of the complex spin traces in each individual slot. Arbitrary ordered lists are allowed, including multiple differences on the same slot. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

variable {r n : ℕ} {C D : ℝ} {f g : Q r → ℂ}

def vary (i : Fin r) (x : K) (F : Q r → ℂ) := fun q => F (q+Pi.single i x) - F q

def Osc : ℕ → ℝ → (Q r → ℂ) → Prop
  | 0,C,F => ∀ q, ‖F q‖≤C
  | n+1,C,F => (∀ q, ‖F q‖≤C) ∧ ∀ i x, Osc n (C*‖x‖) (vary i x F)

theorem Osc.bound (h : Osc n C f) (q : Q r) : ‖f q‖≤C := by
  cases n with
  | zero => exact h q
  | succ n => exact h.1 q

theorem Osc.nn (h : Osc n C f) : 0≤C := (norm_nonneg _).trans (h.bound 0)

theorem Osc.drop (h : Osc (n+1) C f) : Osc n C f := by
  induction n generalizing f C with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun i x => ih (h.2 i x)⟩

theorem Osc.mono (h : Osc n C f) (he : C≤D) : Osc n D f := by
  induction n generalizing f C D with
  | zero => exact fun q => (h q).trans he
  | succ n ih => exact ⟨fun q => (h.1 q).trans he,fun i x =>
      ih (h.2 i x) (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Osc.shift (h : Osc n C f) (a : Q r) : Osc n C (fun q => f (q+a)) := by
  induction n generalizing f C with
  | zero => exact fun q => h _
  | succ n ih =>
    refine ⟨fun q => h.1 _, fun i x => ?_⟩
    simpa only [vary,add_right_comm _ a (Pi.single i x)] using ih (h.2 i x)

theorem Osc.add (h : Osc n C f) (j : Osc n D g) : Osc n (C+D) (f+g) := by
  induction n generalizing C D f g with
  | zero => exact fun q => (norm_add_le ..).trans (add_le_add (h q) (j q))
  | succ n ih =>
    refine ⟨fun q => (norm_add_le ..).trans (add_le_add (h.1 q) (j.1 q)),fun i x => ?_⟩
    rw [show vary i x (f+g) = vary i x f + vary i x g by funext q; simp only [vary,Pi.add_apply]; abel,
      add_mul]
    exact ih (h.2 i x) (j.2 i x)

theorem Osc.mul (h : Osc n C f) (j : Osc n D g) : Osc n (2^n*C*D) (f*g) := by
  induction n generalizing C D f g with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun q => (norm_mul_le ..).trans (mul_le_mul (h q) (j q) (norm_nonneg _) h.nn)
  | succ n ih =>
    refine ⟨fun q => ((norm_mul_le ..).trans (mul_le_mul (h.1 q) (j.1 q)
      (norm_nonneg _) h.nn)).trans ?_,fun i x => ?_⟩
    · rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h.nn j.nn) (one_le_pow₀ (by norm_num))
    · have he : vary i x (f*g) = vary i x f * g + (fun q => f (q+Pi.single i x)) * vary i x g := by
        funext q
        simp only [vary,Pi.mul_apply,Pi.add_apply,sub_mul,mul_sub]
        abel
      rw [he]
      exact ((ih (h.2 i x) j.drop).add (ih (h.drop.shift _) (j.2 i x))).mono
        (by rw [pow_succ]; exact le_of_eq (by ring))

theorem osc_const (r n : ℕ) (z : ℂ) : Osc n ‖z‖ (fun _ : Q r => z) := by
  induction n generalizing z with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    refine ⟨fun _ => le_rfl,fun i x => ?_⟩
    change Osc n (‖z‖*‖x‖) (fun _ : Q r => z-z)
    rw [sub_self]
    exact (ih 0).mono (by rw [norm_zero]; positivity)

theorem osc_product {V : Type} (s : Finset V) (F : V → Q r → ℂ)
    (h : ∀ i,∃ C,Osc n C (F i)) : ∃ C,Osc n C (fun p => ∏ i∈s,F i p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨_,osc_const ..⟩
  | @insert i s hi ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := h i
    simp only [Finset.prod_insert hi]
    exact ⟨_,hC.mul hB⟩

end UV.DoubleSoft