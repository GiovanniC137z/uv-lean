import UV.ZeroGridBound

/-! Arbitrary finite differences in the charged momentum with uniform normalized estimates for all reciprocal grids. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridRepeatedMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridRepeatedBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


def diff (x : K) (F : K → M) := (fun k => F (k+x)) - F

def Repeated (b : Bool) : ℕ → ℝ → (K → M) → Prop
  | 0,C,f => Box b C f
  | n+1,C,f => Box b C f ∧ ∀ x : K, Repeated b n (C*‖x‖) (diff x f)

theorem Repeated.box (h : Repeated b n C f) : Box b C f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Repeated.nn (h : Repeated b n C f) : 0 ≤ C := h.box.nn

theorem Repeated.drop (h : Repeated b (n+1) C f) : Repeated b n C f := by
  induction n generalizing C f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun x => ih (h.2 x)⟩

theorem Repeated.forget (h : Repeated true n C f) : Repeated false n C f := by
  induction n generalizing C f with
  | zero => exact h.box.forget
  | succ n ih => exact ⟨h.1.forget,fun x => ih (h.2 x)⟩

theorem Repeated.mono (h : Repeated b n C f) (he : C≤D) : Repeated b n D f := by
  induction n generalizing C D f with
  | zero => exact h.box.mono he
  | succ n ih => exact ⟨h.1.mono he,fun x => ih (h.2 x) (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem Repeated.shift (h : Repeated b n C f) (a : K) : Repeated b n C (fun k => f (k+a)) := by
  induction n generalizing f C with
  | zero => exact h.box.shift _
  | succ n ih =>
    refine ⟨h.1.shift a, fun x => ?_⟩
    simpa only [diff,Pi.sub_apply,add_right_comm _ a x] using ih (h.2 x)

theorem Repeated.neg (h : Repeated b n C f) : Repeated b n C (-f) := by
  induction n generalizing f C with
  | zero => exact h.box.neg
  | succ n ih =>
    refine ⟨h.1.neg,fun x => ?_⟩
    rw [show diff x (-f) = -diff x f by funext q; simp only [diff,Pi.sub_apply,Pi.neg_apply]; abel]
    exact ih (h.2 x)

theorem Repeated.scale (h : Repeated b n C f) (a : ℝ) : Repeated b n (|a| *C) (a • f) := by
  induction n generalizing f C with
  | zero => exact h.box.scale _
  | succ n ih =>
    refine ⟨h.1.scale _,fun x => ?_⟩
    rw [show diff x (a • f) = a • diff x f by funext q; simp [diff,smul_sub],mul_assoc]
    exact ih (h.2 x)

theorem Repeated.add (h : Repeated b n C f) (j : Repeated b n D g) :
    Repeated b n (C+D) (f+g) := by
  induction n generalizing C D f g with
  | zero => exact h.box.add j.box
  | succ n ih =>
    refine ⟨h.1.add j.1,fun x => ?_⟩
    rw [show diff x (f+g) = diff x f + diff x g by
      funext q; simp only [diff,Pi.add_apply,Pi.sub_apply]; abel,add_mul]
    exact ih (h.2 x) (j.2 x)

theorem Repeated.mul (h : Repeated b n C f) (j : Repeated c n D g) :
    Repeated (b || c) n (2^n*C*D) (f*g) := by
  induction n generalizing C D f g with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.box.mul j.box
  | succ n ih =>
    refine ⟨(h.1.mul j.1).mono ?_,fun x => ?_⟩
    · rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h.nn j.nn) (one_le_pow₀ (by norm_num))
    · have he : diff x (f*g) = diff x f * g + (fun k => f (k+x)) * diff x g := by
        funext k
        simp only [diff,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,sub_mul,mul_sub]
        abel
      rw [he]
      exact ((ih (h.2 x) j.drop).add (ih (h.drop.shift _) (j.2 x))).mono
        (by rw [pow_succ]; exact le_of_eq (by ring))

theorem repeated_zero (b : Bool) (n : ℕ) : Repeated b n 0 0 := by
  have h : Box b 0 0 :=
    ⟨⟨measurable_const,by simp,fun _ => ⟨integrable_zero _ _ _, by simp⟩⟩,by simp⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ⟨h,fun x => by rw [zero_mul,show diff x 0 = 0 by funext q; simp [diff]]; exact ih⟩

theorem repeated_sum {α : Type*} (s : Finset α) (f : α → K → M) (d : α → ℝ)
    (h : ∀ i∈s,Repeated b n (d i) (f i)) :
    Repeated b n (∑ i∈s,d i) (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact repeated_zero ..
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end UV.ChargedGrid