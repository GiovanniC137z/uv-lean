import UV.ThermalFreeDiagonal
import UV.ThermalDuhamelDiagonal
import Mathlib.Analysis.Normed.Ring.Units

/-! The cycle criterion in `prop:visit-cycle-uv` needs a finite family of
arrows or stronger summability than the operator-norm smallness condition.
A single slot suffices to test a countable family of parallel self-arrows. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexInnerProductSpace
open UV.ThermalPair UV.ThermalPair.Duhamel

namespace UV.CountableVisitArrows

abbrev Mode := (n : ℕ) × Fin (2 ^ n)
abbrev Slot := OccupationHilbert Mode

def coefficient (n : ℕ) : ℝ := 4⁻¹ * ((2 : ℝ) ^ n)⁻¹

private theorem coef_pos (n : ℕ) : 0 < coefficient n := by unfold coefficient; positivity

private theorem coef_geometric : HasSum coefficient (1/2) := by
  convert
    (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_left (4:ℝ)⁻¹ using 1
  · ext n; simp [coefficient, inv_pow]
  · norm_num

def basis : HilbertBasis Mode ℂ Slot := ⟨LinearIsometryEquiv.refl ℂ _⟩

private theorem coord (i : Mode) (x : Slot) : ⟪basis i, x⟫ = x i := by
  rw [← basis.repr_apply_apply]; rfl

def blockWeight (n : ℕ) (i : Mode) : ℂ := if i.1 = n then (coefficient n : ℂ) else 0

private theorem blockWeight_bound (n : ℕ) (i : Mode) : ‖blockWeight n i‖ ≤ coefficient n := by
  unfold blockWeight
  split <;> simp [abs_of_pos (coef_pos n), (coef_pos n).le]

/-- One self-arrow is supported on a block of dimension `2^n`. -/
def arrow (n : ℕ) : Slot →L[ℂ] Slot :=
  occupationDiagonal (blockWeight n) (coef_pos n).le (blockWeight_bound n)

private theorem arrow_norm (n : ℕ) : ‖arrow n‖ ≤ coefficient n :=
  occupationDiagonal_norm _ _ _

theorem arrow_norm_eq (n : ℕ) : ‖arrow n‖ = coefficient n := by
  let i : Mode := ⟨n, ⟨0, by positivity⟩⟩
  have hv := basis.orthonormal.norm_eq_one i
  have hii : basis i i = 1 := by rw [← coord, orthonormal_iff_ite.mp basis.orthonormal]; simp
  have value : ⟪basis i, arrow n (basis i)⟫ = (coefficient n : ℂ) := by
    rw [coord, arrow, occupationDiagonal_apply, hii, mul_one]
    simp [blockWeight, i]
  apply le_antisymm (arrow_norm n)
  calc
    coefficient n = ‖⟪basis i, arrow n (basis i)⟫‖ := by simp [value, abs_of_pos (coef_pos n)]
    _ ≤ ‖basis i‖ * ‖arrow n (basis i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖arrow n‖ := by simpa [hv] using (arrow n).le_opNorm (basis i)

/-- The entire countable chart has exactly half the allowed unit budget. -/
theorem chart_norm_sum : (∑' n, ‖arrow n‖) = 1 / 2 := by
  simpa only [arrow_norm_eq] using coef_geometric.tsum_eq

private theorem finite_block_sum (n : ℕ) :
    (∑ j : Fin (2 ^ n), (innerSL ℂ (basis ⟨n,j⟩)).smulRight
        ((coefficient n : ℂ) • basis ⟨n,j⟩)) = arrow n := by
  ext x i
  rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply, coord, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, arrow, occupationDiagonal_apply]
  rcases i with ⟨k,l⟩
  have hb (j : Fin (2^n)) : basis ⟨n,j⟩ ⟨k,l⟩ = if (⟨k,l⟩ : Mode) = ⟨n,j⟩ then 1 else 0 := by
    rw [← coord, orthonormal_iff_ite.mp basis.orthonormal]
  simp_rw [hb]
  by_cases he : k = n
  · subst k
    simp [blockWeight, mul_comm]
  · simp [blockWeight, he]

/-- Every arrow individually admits a finite nuclear decomposition. -/
theorem arrow_nuclear (n : ℕ) : NuclearCost (Fin (2 ^ n)) (arrow n) (1/4) := by
  refine ⟨fun j => basis ⟨n,j⟩, fun j => (coefficient n : ℂ) • basis ⟨n,j⟩,
    (hasSum_fintype _).summable, ?_, ?_⟩
  · simp [basis.orthonormal.norm_eq_one, norm_smul, coefficient]
    field_simp
    norm_num
  · rw [← finite_block_sum]
    exact hasSum_fintype _

theorem chart_small : (∑' n, ‖arrow n‖) < 1 := by rw [chart_norm_sum]; norm_num

def total : Slot →L[ℂ] Slot := ∑' n, arrow n

theorem sum_arrows : HasSum arrow total :=
  (coef_geometric.summable.of_nonneg_of_le (fun _ => norm_nonneg _) arrow_norm).of_norm.hasSum

theorem pivot_invertible : IsUnit (1 - total) :=
  (Units.oneSub total ((norm_tsum_le_tsum_norm (coef_geometric.summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) arrow_norm)).trans_lt chart_small)).isUnit

private theorem total_coordinate (i : Mode) (x : Slot) : total x i = (coefficient i.1 : ℂ) * x i := by
  obtain ⟨n,j⟩ := i
  have he := ((ContinuousLinearMap.apply ℂ Slot x).hasSum sum_arrows).mapL (innerSL ℂ (basis ⟨n,j⟩))
  simp only [ContinuousLinearMap.apply_apply, innerSL_apply, coord] at he
  rw [← he.tsum_eq, tsum_eq_single n]
  · simp [arrow, blockWeight]
  · intro k hk
    simp [arrow, blockWeight, Ne.symm hk]

/-- The summed operator has no finite nuclear cost in any rank-one
decomposition. Its diagonal absolute trace has mass `1/4` in every block. -/
theorem total_not_nuclear (ι : Type*) (K : ℝ) : ¬ NuclearCost ι total K := by
  intro h
  have hs := (h.diagonal basis).1
  have diag (i : Mode) : ‖⟪basis i, total (basis i)⟫‖ = coefficient i.1 := by
    rw [coord, total_coordinate]
    have hb : basis i i = 1 := by rw [← coord, orthonormal_iff_ite.mp basis.orthonormal]; simp
    simp [hb, abs_of_pos (coef_pos _)]
  simp_rw [diag] at hs
  have hrows := hs.sigma
  have row (n : ℕ) : (∑' _ : Fin (2 ^ n), coefficient n) = 1/4 := by
    simp [coefficient]
    field_simp
  simp only [row] at hrows
  have contra := (summable_const_iff (1/4 : ℝ)).mp hrows
  norm_num at contra

/-- The finite section on the first `N` complete blocks. This matrix is
diagonal in the mode basis of the single charged slot. -/
def sectionPivot (N : ℕ) :
    Matrix ((n : Fin N) × Fin (2 ^ n.val)) ((n : Fin N) × Fin (2 ^ n.val)) ℝ :=
  Matrix.diagonal (fun i => 1 - coefficient i.1.val)

/-- Despite invertibility of the full pivot, ordinary finite-section
determinants tend to zero, with a geometric upper bound. -/
theorem section_determinants_vanish :
    Tendsto (fun N => (sectionPivot N).det) atTop (𝓝 0) := by
  have unit (n : ℕ) : coefficient n ≤ 1 := by
    have h : coefficient n ≤ 1/2 :=
      (Summable.le_tsum coef_geometric.summable n (fun k _ => (coef_pos k).le)).trans_eq coef_geometric.tsum_eq
    linarith
  have shell (n : ℕ) : (1 - coefficient n) ^ (2 ^ n) ≤ Real.exp (-(1/4)) := by
    calc
      _ ≤ (Real.exp (-coefficient n)) ^ (2 ^ n) :=
        pow_le_pow_left₀ (sub_nonneg.mpr (unit n))
          (by linarith only [Real.add_one_le_exp (-coefficient n)]) _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp [coefficient]
        field_simp
  apply squeeze_zero (fun N => ?_) (fun N => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : -((1:ℝ)/4) < 0)))
  · simp only [sectionPivot, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (unit _)
  · rw [sectionPivot, Matrix.det_diagonal, Fintype.prod_sigma]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => pow_nonneg (sub_nonneg.mpr (unit (i : Fin N))) _)
      (fun i _ => shell (i : Fin N))

/-- The weight-one self-arrows meet the one-slot cycle and smallness hypotheses.
Their sum violates the trace-class requirement at the very first Schur pivot. -/
theorem visit_cycle_counterexample (ι : Type*) :
    (∀ n, NuclearCost (Fin (2 ^ n)) (arrow n) (1 / 4)) ∧
    HasSum arrow total ∧ (∑' n, ‖arrow n‖) < 1 ∧ IsUnit (1 - total) ∧
    (∀ K : ℝ, ¬ NuclearCost ι total K) ∧
    Tendsto (fun N => (sectionPivot N).det) atTop (𝓝 0) :=
  ⟨arrow_nuclear, sum_arrows, chart_small, pivot_invertible,
    total_not_nuclear ι, section_determinants_vanish⟩

end UV.CountableVisitArrows

namespace UV.CountableVisitArrows

/-- Each finite block realizes its nuclear norm. The estimate in the opposite
direction holds for every decomposition, in every complete Hilbert basis. -/
theorem block_trace_norm (n : ℕ) {ι : Type*} (b : HilbertBasis ι ℂ Slot) :
    diagonalTrace b (arrow n) = 1/4 ∧
    sInf {C : ℝ | ∃ J : Type, NuclearCost J (arrow n) C} = 1/4 := by
  have tr : diagonalTrace b (arrow n) = 1/4 := by
    rw [diagonalTrace_of_rank_series b (fun j : Fin (2 ^ n) => basis ⟨n,j⟩)
      (fun j => (coefficient n : ℂ) • basis ⟨n,j⟩) ((hasSum_fintype _).summable)
      ((finite_block_sum n) ▸ hasSum_fintype _)]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, basis.orthonormal.norm_eq_one,
      coefficient]
    field_simp
  refine ⟨tr, IsLeast.csInf_eq ⟨⟨Fin (2 ^ n), arrow_nuclear n⟩, ?_⟩⟩
  rintro C ⟨J, h⟩
  have hC := (norm_tsum_le_tsum_norm (h.diagonal b).1).trans (h.diagonal b).2
  change ‖diagonalTrace b (arrow n)‖ ≤ C at hC
  simpa [tr] using hC

end UV.CountableVisitArrows
