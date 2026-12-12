import UV.WilsonSmoothChart
import UV.ContinueWilsonVisitBudgetLaw

/-! The transverse symbol of the selected even copies, and integration
of the complete visit cost under the normalized return law. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set
open scoped ENNReal

def wedge (p u : Fin 4 → ℝ) (i k : Fin 4) := p i*u k - p k*u i

theorem transverse_square (p u : Fin 4 → ℝ) (h : ∑ i,p i*u i=0) :
    (∑ i,∑ k with i<k, (wedge p u i k)^2) = (∑ i,p i^2)*(∑ i,u i^2) := by
  let f := fun i k => if i<k then (wedge p u i k)^2 else 0
  let P := ∑ i,p i^2
  let U := ∑ i,u i^2
  have eq (i k : Fin 4) : f i k + f k i =
      p i^2*u k^2+u i^2*p k^2-2*((p i*u i)*(p k*u k)) := by
    rcases lt_trichotomy i k with l|l|l
    · simp only [f,if_pos l,if_neg l.not_gt,wedge]; ring
    · subst k; simp only [f,lt_self_iff_false,if_false]; ring
    · simp only [f,if_pos l,if_neg l.not_gt,wedge]; ring
  let a := ∑ i,∑ k,f i k
  have double : a+a = P*U+U*P-2*((∑ i,p i*u i)*(∑ k,p k*u k)) := by
    calc
      _ = (∑ i,∑ k,f i k)+(∑ i,∑ k,f k i) := congrArg (a+·) Finset.sum_comm
      _ = ∑ i,∑ k,(f i k + f k i) := by simp only [← sum_add_distrib]
      _ = _ := by
        simp only [eq,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,P,U]
  rw [h] at double
  simp only [Finset.sum_filter]
  change a=P*U
  linarith

theorem derivative_square (p u : Fin 4 → ℝ) (h : ∑ i,p i*u i=0) :
    (∑ j,∑ i,∑ k with i<k, (p j*wedge p u i k)^2) = (∑ i,p i^2)^2*(∑ i,u i^2) := by
  simp only [mul_pow,← Finset.mul_sum,transverse_square p u h,← Finset.sum_mul]
  ring

theorem normalized_visit_budget {d : ℝ} (hd : 0<d) (n : ℕ) :
    (∫⁻ r in Ici (0:ℝ), (wilsonVisitBudget r)^n ∂((normalizedReturn d).map Subtype.val))<⊤ := by
  rw [normalized_return_projection,Measure.restrict_smul,lintegral_smul_measure]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (return_mass_exact hd).2.1.ne' |>.lt_top)
    (wilson_prepared_budget_finite hd n)

end UV.WilsonCharge.Chart
