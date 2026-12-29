import UV.HeatLinkContactDirections

/-! Finite order directional estimates. Each recursive step asserts differentiability everywhere on the real line as well as a bound for the derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r P Q : Connection b → ℝ} {n : ℕ} {f g : Connection b → E}

def Book (r : Connection b → ℝ) : ℕ → (Connection b → ℝ) → (Connection b → E) → Prop
  | 0, P, f => ∀ x, ‖f x‖ ≤ P x
  | n+1, P, f => (∀ x, ‖f x‖ ≤ P x) ∧ ∀ B, Along f B ∧ Book r n (fun x => P x * r B) (diff f B)

theorem Book.bound (h : Book r n P f) : ∀ x, ‖f x‖ ≤ P x := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Book.nn (h : Book r n P f) (x : Connection b) : 0 ≤ P x :=
  (norm_nonneg _).trans (h.bound x)

theorem Book.step (h : Book r (n+1) P f) (B : Connection b) :
    Along f B ∧ Book r n (fun x => P x*r B) (diff f B) := h.2 B

theorem Book.lower (h : Book r (n+1) P f) : Book r n P f := by
  induction n generalizing P f with
  | zero => exact h.bound
  | succ n ih => exact ⟨h.bound,fun B => ⟨(h.step B).1,ih (h.step B).2⟩⟩

theorem Book.mono (h : Book r n P f) (nr : ∀ B, 0 ≤ r B) (hp : ∀ x, P x ≤ Q x) :
    Book r n Q f := by
  have a : ∀ x, ‖f x‖ ≤ Q x := fun x => (h.bound x).trans (hp x)
  induction n generalizing P Q f with
  | zero => exact a
  | succ n ih =>
    refine ⟨a,fun B => ⟨(h.step B).1,?_⟩⟩
    have u := fun x => mul_le_mul_of_nonneg_right (hp x) (nr B)
    exact ih (h.step B).2 u (fun x => ((h.step B).2.bound x).trans (u x))

theorem Book.mixed_bound (h : Book r n P f) (S : List (Connection b)) (l : S.length ≤ n)
    (x : Connection b) : ‖mixed f S x‖ ≤ P x * (S.map r).prod := by
  induction S generalizing n P f with
  | nil => simpa [mixed] using h.bound x
  | cons B S ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      rw [mixed_cons,List.map_cons,List.prod_cons,←mul_assoc]
      exact ih (h.step B).2 (Nat.le_of_succ_le_succ l)

theorem Book.mixed_along (h : Book r n P f) (S : List (Connection b)) (l : S.length < n)
    (B : Connection b) : Along (mixed f S) B := by
  induction S generalizing n P f with
  | nil =>
    cases n with
    | zero => omega
    | succ n => exact (h.step B).1
  | cons A S ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (h.step A).2 (Nat.lt_of_succ_lt_succ l)


end UV.SlabPhoton.Contact
