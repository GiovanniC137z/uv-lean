import UV.HeatLinkContactBook

/-! Product rule for variable bounded linear maps. The bound counts all assignments of the derivative marks to the two factors. -/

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

theorem Book.add (h : Book r n P f) (j : Book r n Q g) :
    Book r n (fun x => P x + Q x) (fun x => f x + g x) := by
  induction n generalizing f g P Q with
  | zero => exact fun x => (norm_add_le ..).trans (add_le_add (h.bound x) (j.bound x))
  | succ n ih =>
    refine ⟨fun x => (norm_add_le ..).trans (add_le_add (h.bound x) (j.bound x)),fun B => ?_⟩
    obtain ⟨d,a⟩ := identifies (f:=fun x => f x + g x) (B:=B)
      (g:=fun x => diff f B x + diff g B x) fun F t =>
        ((h.step B).1 F t).add ((j.step B).1 F t)
    refine ⟨a,?_⟩
    rw [d]
    simp_rw [add_mul]
    exact ih (h.step B).2 (j.step B).2

section

variable {U G : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {A : Connection b → (U →L[ℂ] G)} {u : Connection b → U}

theorem linear_apply {B : Connection b} (h : Along A B) (j : Along u B) :
    diff (fun x => A x (u x)) B =
        (fun x => diff A B x (u x) + A x (diff u B x)) ∧
      Along (fun x => A x (u x)) B := by
  apply identifies
  intro x t
  let L := ContinuousLinearMap.restrictScalarsL ℂ U G ℝ ℝ
  exact (L.hasFDerivAt.comp_hasDerivAt t (h x t)).clm_apply (j x t)

theorem Book.apply (nr : ∀ B, 0 ≤ r B) (h : Book r n P A) (j : Book r n Q u) :
    Book r n (fun x => 2^n * P x * Q x) (fun x => A x (u x)) := by
  induction n generalizing A u P Q with
  | zero =>
    intro x
    simp only [pow_zero,one_mul]
    exact ((A x).le_of_opNorm_le (h.bound x) (u x)).trans
      (mul_le_mul_of_nonneg_left (j.bound x) (h.nn x))
  | succ n ih =>
    refine ⟨?_,fun B => ?_⟩
    · intro x
      refine ((A x).le_of_opNorm_le (h.bound x) (u x)).trans ?_
      exact mul_le_mul (le_mul_of_one_le_left (h.nn x) (one_le_pow₀ (by norm_num)))
        (j.bound x) (norm_nonneg _) (mul_nonneg (by positivity) (h.nn x))
    · obtain ⟨d,a⟩ := linear_apply (h.step B).1 (j.step B).1
      refine ⟨a,?_⟩
      rw [d]
      refine ((ih (h.step B).2 j.lower).add (ih h.lower (j.step B).2)).mono nr (fun x => ?_)
      exact le_of_eq (by ring)

end


end UV.SlabPhoton.Contact
