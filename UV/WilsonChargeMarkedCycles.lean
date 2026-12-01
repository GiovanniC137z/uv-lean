import UV.WilsonChargeVisitPaths
import UV.WilsonChargeFourierMarks
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Absolute mixed spin-momentum words and their real charge derivatives.
Each derivative is assigned to a specific visit, including repeated marks. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory
variable {I : Type*} {n : ℕ}
private abbrev Visits (n : ℕ) := Fin (n+2)

private def pathForm (k : Visits n → I) :
    ContinuousMultilinearMap ℝ (fun _ : Visits n => HSKernel I) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Visits n) ℂ).compContinuousLinearMap
    (fun i => (entryFunctional (k i) (k (i+1))).restrictScalars ℝ)

private theorem pathForm_budget (a : Visits n → HSKernel I) :
    Summable (fun k => ‖pathForm k a‖) ∧
    (∑' k,‖pathForm k a‖)≤ ∏ i, ‖a i‖ := by
  have h := mixed_visit_absolute (fun i => matrixEntry (a i)) (fun i => matrix_entry_square (a i))
  have mass (i : Visits n) : Real.sqrt (∑' p : I×I, ‖matrixEntry (a i) p.1 p.2‖^2)=‖a i‖ := by
    have e := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (a i)
    simpa [matrixEntry,Real.sqrt_sq (norm_nonneg (a i))] using congrArg Real.sqrt e.symm
  simpa only [mass] using h

/-- The complete mixed loop is a bounded multilinear functional on the
Hilbert–Schmidt spaces, even when the visit matrices are all different. -/
def mixedVisitTrace (I : Type*) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Visits n => HSKernel I) ℂ := by
  let S (a : Visits n→HSKernel I) := ∑' k,pathForm k a
  let P := MultilinearMap.mk' (R:=ℝ) S (fun a i x y => by
    dsimp only [S]
    simp_rw [ContinuousMultilinearMap.map_update_add]
    exact (pathForm_budget (Function.update a i x)).1.of_norm.tsum_add
      (pathForm_budget (Function.update a i y)).1.of_norm) (fun a i c x => by
    dsimp only [S]
    simp_rw [ContinuousMultilinearMap.map_update_smul]
    exact ((pathForm_budget (Function.update a i x)).1.of_norm.tsum_const_smul c))
  apply P.mkContinuous 1
  intro a
  rw [one_mul]
  exact (norm_tsum_le_tsum_norm (pathForm_budget a).1).trans (pathForm_budget a).2

theorem mixed_visit_trace_norm (I : Type*) (n : ℕ) : ‖mixedVisitTrace I n‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro a
  rw [one_mul]
  exact (norm_tsum_le_tsum_norm (pathForm_budget a).1).trans (pathForm_budget a).2

theorem mixed_visit_trace_paths (a : Visits n → HSKernel I) :
    mixedVisitTrace I n a=∑' k,mixedVisitPath (fun i => matrixEntry (a i)) k := rfl

-- A counter records the derivatives already assigned to each visit.
def markedLoop (a : ℕ→HSKernel I) (count : Visits n→ℕ) : ℕ→ℂ
  | 0 => mixedVisitTrace I n (fun i => a (count i))
  | p+1 => ∑ i,markedLoop a (Function.update count i (count i+1)) p

private theorem marked_loop_step (a : ℕ→ℝ→HSKernel I)
    (step : ∀ j e,HasDerivAt (a j) (a (j+1) e) e) (p : ℕ) (count : Visits n→ℕ) (e : ℝ) :
    HasDerivAt (fun t => markedLoop (fun j => a j t) count p)
      (markedLoop (fun j => a j e) count (p+1)) e := by
  induction p generalizing count with
  | zero =>
    let base := fun i => a (count i) e
    have vec : HasDerivAt (fun t i => a (count i) t) (fun i => a (count i+1) e) e :=
      hasDerivAt_pi.mpr (fun i => step (count i) e)
    apply (((mixedVisitTrace I n).hasFDerivAt base).comp_hasDerivAt e vec).congr_deriv
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    apply sum_congr rfl
    intro i _
    apply congrArg (mixedVisitTrace I n)
    funext j
    by_cases h : j=i
    · subst j; simp [Function.update_self]
    · simp [base,Function.update_of_ne h]
  | succ p ih => exact HasDerivAt.fun_sum (fun i _ => ih (Function.update count i (count i+1)))

private theorem counted_loop_derivative (a : ℕ→ℝ→HSKernel I)
    (step : ∀ j e,HasDerivAt (a j) (a (j+1) e) e) (count : Visits n→ℕ) (q : ℕ) :
    iteratedDeriv q (fun t => mixedVisitTrace I n (fun i => a (count i) t)) =
      fun t => markedLoop (fun j => a j t) count q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [iteratedDeriv_succ,ih]; exact funext fun t => (marked_loop_step a step q count t).deriv

theorem counted_loop_smooth (a : ℕ→ℝ→HSKernel I)
    (step : ∀ j e,HasDerivAt (a j) (a (j+1) e) e) (count : Visits n→ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (fun t => mixedVisitTrace I n (fun i => a (count i) t)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro q _
  rw [counted_loop_derivative a step]
  exact fun e => (marked_loop_step a step q count e).differentiableAt

/-- The signed ordered derivative placements and the full Fourier-spin sum
commute. This is an identity for the derivative of the summed loop. -/
theorem iterated_marked_loop (a : ℕ→ℝ→HSKernel I)
    (step : ∀ j e,HasDerivAt (a j) (a (j+1) e) e) (count : Visits n→ℕ) (p : ℕ) (e : ℝ) :
    let path := fun (k : Visits n→I) (t : ℝ) => placeMarks (fun i j => matrixEntry (a j t) (k i) (k (i+1))) p count
    Summable (fun k => ‖path k e‖) ∧
      iteratedDeriv p (fun t => mixedVisitTrace I n (fun i => a (count i) t)) e = ∑' k,path k e := by
  intro path
  rw [counted_loop_derivative a step]
  dsimp only [path]
  induction p generalizing count with
  | zero =>
    exact ⟨(pathForm_budget (fun i => a (count i) e)).1,mixed_visit_trace_paths _⟩
  | succ p ih =>
    let f := fun (i : Visits n) (k : Visits n→I) => placeMarks (fun j l => matrixEntry (a l e) (k j) (k (j+1))) p (Function.update count i (count i+1))
    have hn (i : Visits n) : Summable (fun k => ‖f i k‖) := (ih (Function.update count i (count i+1))).1
    have sn : Summable (fun k => ∑ i, ‖f i k‖) := summable_sum (fun i _ => hn i)
    refine ⟨sn.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sum_le _ (fun i => f i k)),?_⟩
    change (∑ i,markedLoop (fun j => a j e) (Function.update count i (count i+1)) p) = ∑' k,∑ i,f i k
    rw [Summable.tsum_finsetSum (fun i _ => (hn i).of_norm)]
    exact sum_congr rfl fun i _ => (ih (Function.update count i (count i+1))).2

end UV.WilsonCharge
