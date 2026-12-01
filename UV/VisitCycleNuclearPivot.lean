import UV.VisitCycleTraceRepair
import UV.WilsonSoftFredholm

/-! Ordinary finite-section determinants for a trace-summable charged pivot.
The Hilbert slot can have any dimension; the arrows need not commute. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel UV.SectorPlane UV.WilsonSoft
open scoped ComplexInnerProductSpace Topology
variable {H I J B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem nuclear_square_columns {A : Op H} {K : ℝ} (h : NuclearCost I A K) (b : HilbertBasis J ℂ H) :
    Summable (fun i => ‖A (b i)‖^2) := by
  have hd := ((h.sandwich A.adjoint 1).diagonal b).1
  apply hd.congr
  intro i
  simp only [mul_one,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  change ‖(‖A (b i)‖:ℂ)^2‖=_
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

def pivotDet (b : HilbertBasis J ℂ H) (A : Op H) : ℂ :=
  Complex.exp (-diagonalTrace b A - ∑' n : ℕ, diagonalTrace b (A^(n+2)) / ((n:ℂ)+2))

private theorem cycle_trace (b : HilbertBasis J ℂ H) (A : Op H) (n : ℕ) :
    hsPowerTrace b A n = diagonalTrace b (A^(n+2)) := by
  unfold hsPowerTrace diagonalTrace
  apply tsum_congr; intro i
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [show A^(n+2)=A*(A^n*A) by rw [←pow_succ,←pow_succ'],ContinuousLinearMap.mul_apply]

theorem pivot_det_basis {J' : Type*} (b : HilbertBasis J ℂ H) (c : HilbertBasis J' ℂ H)
    {A : Op H} {K : ℝ} (h : NuclearCost I A K) : pivotDet b A = pivotDet c A := by
  have tr (n : ℕ) : diagonalTrace b (A^(n+2))=diagonalTrace c (A^(n+2)) := by
    have hp := (h.sandwich (A^(n+1)) 1).diagonalTrace_eq b c
    simpa only [mul_one,←pow_succ] using hp
  simp only [pivotDet,h.diagonalTrace_eq b c,tr]

theorem nuclear_pivot_sections [DecidableEq J] (b : HilbertBasis J ℂ H) {A : Op H}
    {K : ℝ} (h : NuclearCost I A K) (chart : ‖A‖<1) :
    pivotDet b A ≠ 0 ∧ Tendsto (fun s : Finset J => (1-schurSection b s A).det) atTop (𝓝 (pivotDet b A)) := by
  have tr := (h.diagonal b).1.of_norm.hasSum
  have finiteTrace : Tendsto (fun s : Finset J => (schurSection b s A).trace) atTop (𝓝 (diagonalTrace b A)) := by
    change Tendsto _ atTop _ at tr
    apply tr.congr
    intro s
    exact (Finset.sum_coe_sort s _).symm
  have reg := (hilbert_schmidt_regularized_sections b A chart (nuclear_square_columns h b)).2
  have lim := reg.div (Complex.continuous_exp.continuousAt.tendsto.comp finiteTrace) (Complex.exp_ne_zero _)
  refine ⟨Complex.exp_ne_zero _,?_⟩
  change Tendsto (fun s : Finset J => _ * Complex.exp (schurSection b s A).trace / Complex.exp (schurSection b s A).trace) _ _ at lim
  simpa only [Function.comp_apply,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _),←Complex.exp_sub,
    cycle_trace,pivotDet,sub_eq_add_neg,add_comm] using lim

theorem trace_summable_pivot [DecidableEq J] (b : HilbertBasis J ℂ H)
    (indices : B → Type*) (arrows : B → Op H) (cost : B → ℝ)
    (nuclear : ∀ e, NuclearCost (indices e) (arrows e) (cost e)) (budget : Summable cost)
    (chart : (∑' e, ‖arrows e‖)<1) :
    let A := ∑' e,arrows e
    IsUnit (1-A) ∧ pivotDet b A ≠ 0 ∧
      Tendsto (fun s : Finset J => (1-schurSection b s A).det) atTop (𝓝 (pivotDet b A)) := by
  intro A
  obtain ⟨h,hA⟩ := UV.VisitCycleTraceRepair.nuclear_arrow_sum indices arrows cost nuclear budget
  have small : ‖A‖<1 := (norm_tsum_le_tsum_norm h).trans_lt chart
  exact ⟨isUnit_one_sub_of_norm_lt_one small,nuclear_pivot_sections b hA small⟩

end UV.VisitCycle
