import UV.WilsonChargePhase
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The finite determinant Leibniz expansion with any number of distinguished
charge marks. Repeated marks on the same matrix entry are included. -/
noncomputable section
namespace UV.WilsonCharge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Place one labeled mark at a time on the factors in a permutation word.
The counts record marks already present before the next placement. -/
def placeMarks (W : ι → ℕ → ℂ) : ℕ → (ι→ℕ) → ℂ
  | 0, counts => ∏ i, W i (counts i)
  | n+1, counts => ∑ i, placeMarks W n (Function.update counts i (counts i+1))

private theorem placements_derivative (B : ι→ℕ→ℝ→ℂ)
    (step : ∀ i k e,HasDerivAt (B i k) (B i (k+1) e) e) (n : ℕ) (counts : ι→ℕ) (e : ℝ) :
    HasDerivAt (fun t => placeMarks (fun i k => B i k t) n counts)
      (placeMarks (fun i k => B i k e) (n+1) counts) e := by
  induction n generalizing counts with
  | zero =>
    have d := HasDerivAt.fun_finset_prod (u:=univ) (fun i _ => step i (counts i) e)
    apply d.congr_deriv
    apply sum_congr rfl
    intro i _
    rw [placeMarks,←prod_erase_mul _ _ (mem_univ i)]
    simp only [Function.update_self,smul_eq_mul]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  | succ n ih =>
    exact HasDerivAt.fun_sum (fun i _ => ih (Function.update counts i (counts i+1)))

/-- Signed permutation sum for the n-marked determinant. -/
def determinantMarks (A : ℕ→Matrix ι ι ℂ) (n : ℕ) : ℂ :=
  ∑ p : Equiv.Perm ι, ((Equiv.Perm.sign p : ℤ):ℂ) *
    placeMarks (fun i k => A k (p i) i) n 0

/-- The exact n-th real derivative, retaining every placement and sign. -/
theorem finite_determinant_marks (A : ℕ→ℝ→Matrix ι ι ℂ)
    (step : ∀ k e i j,HasDerivAt (fun t => A k t i j) (A (k+1) e i j) e) :
    let D := fun n e => determinantMarks (fun j => A j e) n
    ContDiff ℝ (⊤:ℕ∞) (fun t => (A 0 t).det) ∧
    ∀ n, iteratedDeriv n (fun t => (A 0 t).det) = D n := by
  intro D
  have d (n : ℕ) (e : ℝ) : HasDerivAt (D n) (D (n+1) e) e := by
    apply HasDerivAt.fun_sum
    intro p _
    exact (placements_derivative (fun i k t => A k t (p i) i)
      (fun i k t => step k t (p i) i) n 0 e).const_mul _
  have exactD (n : ℕ) : iteratedDeriv n (fun t => (A 0 t).det) = D n := by
    induction n with
    | zero => funext t; simp [D,determinantMarks,placeMarks,Matrix.det_apply']
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun e => (d n e).deriv
  refine ⟨contDiff_iff_iteratedDeriv.mpr ⟨fun n _ => ?_,fun n _ => ?_⟩,exactD⟩
  · rw [exactD]; exact continuous_iff_continuousAt.mpr fun e => (d n e).continuousAt
  · rw [exactD]; exact fun e => (d n e).differentiableAt

end UV.WilsonCharge
