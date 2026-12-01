import UV.ThermalDuhamelDiagonal
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Trace-summable parallel arrows on one charged Hilbert slot.
The operator-norm chart controls inversion. The sum of nuclear costs controls
the diagonal trace and the ordinary product of the finite-section pivots. -/

noncomputable section
namespace UV.VisitCycleTraceRepair
open Real Filter UV.ThermalPair.Duhamel
open scoped Topology ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Combining all rank-one expansions gives a single nuclear decomposition
for the sum, even when the individual arrows do not commute. -/
theorem nuclear_arrow_sum {B : Type*} (I : B → Type*) (A : B → Op H) (cost : B → ℝ)
    (nuclear : ∀ b, NuclearCost (I b) (A b) (cost b)) (budget : Summable cost) :
    Summable (fun b => ‖A b‖) ∧ NuclearCost (Sigma I) (∑' b, A b) (∑' b, cost b) := by
  choose u v row rowCost rowSum using nuclear
  let c := fun p : Sigma I => ‖u p.1 p.2‖ * ‖v p.1 p.2‖
  let R := fun p : Sigma I => (innerSL ℂ (u p.1 p.2)).smulRight (v p.1 p.2)
  have cn (p : Sigma I) : 0 ≤ c p := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have sr := budget.of_nonneg_of_le (fun b => tsum_nonneg (fun i => cn ⟨b,i⟩)) rowCost
  have sc : Summable c := (summable_sigma_of_nonneg cn).2 ⟨row,sr⟩
  have rn (p : Sigma I) : ‖R p‖ ≤ c p := by simp [R,c,ContinuousLinearMap.norm_smulRight_apply]
  have ops : Summable R := sc.of_norm_bounded rn
  have allrows := ops.hasSum.sigma rowSum
  have bound (b) : ‖A b‖ ≤ ∑' i, c ⟨b,i⟩ := by
    rw [←(rowSum b).tsum_eq]
    exact (norm_tsum_le_tsum_norm ((row b).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => rn ⟨b,i⟩))).trans
      (((row b).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => rn ⟨b,i⟩)).tsum_le_tsum (fun i => rn ⟨b,i⟩) (row b))
  refine ⟨sr.of_nonneg_of_le (fun _ => norm_nonneg _) bound,
    fun p => u p.1 p.2, fun p => v p.1 p.2, sc, ?_, ?_⟩
  · exact sc.tsum_sigma.trans_le (sr.tsum_le_tsum rowCost budget)
  · exact allrows.tsum_eq ▸ ops.hasSum

/-- For a positive operator diagonal in the given basis, the sum of the
diagonal entries realizes the nuclear cost without any loss. -/
theorem diagonal_nuclear_cost {J : Type*} (e : HilbertBasis J ℂ H)
    (A : Op H) (a : J → ℝ) (nn : ∀ i, 0 ≤ a i)
    (diag : ∀ i, A (e i) = (a i:ℂ) • e i) (trace : Summable a) :
    NuclearCost J A (∑' i, a i) := by
  let v := fun i => A (e i)
  let R := fun i => (innerSL ℂ (e i)).smulRight (v i)
  have cost (i) : ‖e i‖ * ‖v i‖ = a i := by
    simp [v,diag, norm_smul, e.orthonormal.norm_eq_one, abs_of_nonneg (nn i)]
  have mass := trace.congr fun i => (cost i).symm
  have ops : Summable R := mass.of_norm_bounded fun i => by simp [R, ContinuousLinearMap.norm_smulRight_apply]
  refine ⟨e, v, mass, (tsum_congr cost).le, ?_⟩
  suffices sum : (∑' i, R i) = A from sum ▸ ops.hasSum
  ext x
  have lhs := (ContinuousLinearMap.apply ℂ H x).hasSum ops.hasSum
  apply lhs.unique
  convert (e.hasSum_repr x).mapL A using 1
  funext i
  simp [v, R, e.repr_apply_apply]

/-- Finite coordinate compression of an actual pivot on the one Hilbert
slot in the indicated orthonormal basis. -/
def pivotSection {J : Type*} (e : HilbertBasis J ℂ H) (U : Op H) (s : Finset J) : Matrix s s ℂ :=
  fun i j => ⟪e i.val, (1-U) (e j.val)⟫

omit [CompleteSpace H] in
private theorem section_det {J : Type*} [DecidableEq J] (e : HilbertBasis J ℂ H) (U : Op H) (a : J → ℝ)
    (diag : ∀ i, U (e i) = (a i : ℂ) • e i) (s : Finset J) :
    (pivotSection e U s).det = ((∏ i∈s, (1 - a i)) : ℝ) := by
  classical
  have mat : pivotSection e U s = Matrix.diagonal (fun i : s => (1:ℂ) - a i.val) := by
    ext i j
    change ⟪e i.val,(1-U) (e j.val)⟫ = _
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, diag, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
    by_cases eq : i = j
    · subst j; simp
    · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
      simp [ne, eq]
  rw [mat,Matrix.det_diagonal,Finset.prod_coe_sort s (fun i => (1:ℂ) - a i)]
  simp

/-- The repair for nonnegative common-basis diagonal arrows. The complex
finite-section determinants converge on the full directed set of finite
subsets to the positive ordinary product, so all cofinal coordinate
exhaustions yield the same value. -/
theorem positive_diagonal_pivot {B J : Type*} [DecidableEq J] (I : B → Type*) (e : HilbertBasis J ℂ H)
    (A : B → Op H) (a : B → J → ℝ) (cost : B → ℝ)
    (nn : ∀ b i, 0 ≤ a b i) (diag : ∀ b i, A b (e i) = (a b i:ℂ) • e i)
    (nuclear : ∀ b, NuclearCost (I b) (A b) (cost b)) (budget : Summable cost)
    (chart : ∑' b, ‖A b‖ < 1) :
    let U := ∑' b, A b
    let eig := fun i => ∑' b, a b i
    let D := exp (∑' i, log (1 - eig i))
    NuclearCost (Sigma I) U (∑' b, cost b) ∧ IsUnit (1-U) ∧
      Summable eig ∧ (∑' i, eig i) ≤ ∑' b, cost b ∧
      (∀ i, U (e i) = (eig i:ℂ) • e i) ∧ HasProd (fun i => 1 - eig i) D ∧ 0 < D ∧
      Tendsto (fun s : Finset J => (pivotSection e U s).det) atTop (𝓝 (D:ℂ)) := by
  intro U eig D
  obtain ⟨opnorm,nuc⟩ := nuclear_arrow_sum I A cost nuclear budget
  have ha (b i) : a b i ≤ ‖A b‖ := by
    have h := (A b).le_opNorm (e i)
    simpa [diag,norm_smul,e.orthonormal.norm_eq_one,abs_of_nonneg (nn b i)] using h
  have rows (i) := opnorm.of_nonneg_of_le (fun b => nn b i) (fun b => ha b i)
  have ln (i) : 0 ≤ eig i := tsum_nonneg fun b => nn b i
  have small (i) : eig i < 1 := ((rows i).tsum_le_tsum (fun b => ha b i) opnorm).trans_lt chart
  have eigen (i) : U (e i) = (eig i : ℂ) • e i := by
    have lhs := (ContinuousLinearMap.apply ℂ H (e i)).hasSum opnorm.of_norm.hasSum
    have rhs := ((rows i).hasSum.mapL Complex.ofRealCLM).smul_const (e i)
    exact lhs.unique (rhs.congr_fun fun b => diag b i)
  have trace : Summable (fun i => ‖⟪e i,U (e i)⟫‖) ∧ (∑' i, ‖⟪e i,U (e i)⟫‖) ≤ ∑' b, cost b := nuc.diagonal e
  have val (i) : ‖⟪e i,U (e i)⟫‖ = eig i := by
    rw [eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]
    simp [abs_of_nonneg (ln i)]
  simp_rw [val] at trace
  have logs : Summable (fun i => log (1-eig i)) := by simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable trace.1.neg
  have prod := Real.hasProd_of_hasSum_log (fun i => sub_pos.mpr (small i)) logs.hasSum
  have sections : Tendsto (fun s : Finset J => ((∏ i∈s, (1-eig i)):ℝ)) atTop (𝓝 D) := prod
  refine ⟨nuc, (Units.oneSub U ((norm_tsum_le_tsum_norm opnorm).trans_lt chart)).isUnit,trace.1,trace.2,eigen,prod,exp_pos _,?_⟩
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp sections).congr fun s => (section_det e U eig eigen s).symm


/-- In the one-slot diagonal setting the repair is stated directly with
the sum of the true arrow traces. A finite set of trace-class arrows
automatically meets the outer summability hypothesis. -/
theorem trace_summable_repair {B J : Type*} [DecidableEq J] (e : HilbertBasis J ℂ H)
    (A : B → Op H) (a : B → J → ℝ)
    (nn : ∀ b i, 0 ≤ a b i) (diag : ∀ b i, A b (e i) = (a b i:ℂ) • e i)
    (innerTrace : ∀ b, Summable (a b)) (outerTrace : Summable (fun b => ∑' i, a b i))
    (chart : ∑' b, ‖A b‖ < 1) :
    let U := ∑' b, A b
    let eig := fun i => ∑' b, a b i
    let D := exp (∑' i, log (1 - eig i))
    NuclearCost J U (∑' b, ∑' i, a b i) ∧ IsUnit (1-U) ∧
      (∑' i, eig i) = (∑' b, ∑' i, a b i) ∧
      HasProd (fun i => 1 - eig i) D ∧ 0 < D ∧
      Tendsto (fun s : Finset J => (pivotSection e U s).det) atTop (𝓝 (D:ℂ)) := by
  intro U eig D
  have each (b) := diagonal_nuclear_cost e (A b) (a b) (nn b) (diag b) (innerTrace b)
  obtain ⟨_,unit,ts,_,eigen,prod,pos,sections⟩ := positive_diagonal_pivot (fun _ => J) e A a _ nn diag each outerTrace chart
  have full : Summable (fun p : B × J => a p.1 p.2) := (summable_prod_of_nonneg (fun p => nn p.1 p.2)).2 ⟨innerTrace,outerTrace⟩
  have eq : (∑' i, eig i) = ∑' b, ∑' i, a b i := full.tsum_comm
  exact ⟨eq ▸ diagonal_nuclear_cost e U eig (fun i => tsum_nonneg fun b => nn b i) eigen ts,
    unit, eq, prod, pos, sections⟩

/-- For a nonnegative diagonal spectrum strictly below one, the ordinary
coordinate determinant has a positive limit exactly when the diagonal is
summable. This also rules out a nonzero product for the counterexample. -/
theorem positive_product_iff_trace {J : Type*} (a : J → ℝ) (nn : ∀ i, 0 ≤ a i)
    (small : ∀ i, a i < 1) :
    (∃ D : ℝ, 0 < D ∧ HasProd (fun i => 1 - a i) D) ↔ Summable a := by
  constructor
  · rintro ⟨D,dp,hD⟩
    classical
    have conv : Tendsto (fun s : Finset J => ∏ i∈s, (1-a i)) atTop (𝓝 D) := hD
    obtain ⟨s₀,large⟩ := eventually_atTop.1 (conv.eventually (lt_mem_nhds (show D/2 < D by linarith)))
    apply summable_of_sum_le nn (c := -log (D/2))
    intro s
    let t := s₀ ∪ s
    have lo := large t (Finset.subset_union_left)
    have up : (∏ i∈t, (1-a i)) ≤ exp (-(∑ i∈t, a i)) := by
      rw [←Finset.sum_neg_distrib, exp_sum]
      exact Finset.prod_le_prod (fun i _ => (sub_pos.mpr (small i)).le) (fun i _ => one_sub_le_exp_neg (a i))
    have hl := (log_le_iff_le_exp (half_pos dp)).mpr (lo.le.trans up)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁:=s₀) (s₂:=s))
      (fun i _ _ => nn i)).trans (by linarith)
  · intro hs
    have logs : Summable (fun i => log (1-a i)) := by
      simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
    exact ⟨_,exp_pos _,Real.hasProd_of_hasSum_log (fun i => sub_pos.mpr (small i)) logs.hasSum⟩

end UV.VisitCycleTraceRepair
