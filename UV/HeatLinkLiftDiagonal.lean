import UV.HeatLinkWilsonPhaseCost

/-! The diagonal survives arbitrary real phases. Any loss in squared
norm is at most the absolute sum of distinct-lift overlaps. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace UV.HeatLinkMarks

theorem uniform_lift_sum (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) :
    ∃ D : ℝ, 0≤D ∧ ∀ z : OSFourSpace,
    let f := fun k : NormalReciprocalLattice b => liftSize σ ((k:OSFourSpace)+z)
    Summable f ∧ (∑' k, f k)≤D := by
  let a := (4*σ^2)⁻¹
  let C := ((4*π*σ^2)^2*σ^2)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨B,hB,H⟩ := normal_lattice_exponential_shifts b (a := 1) zero_lt_one
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨(C*exp a⁻¹)*B,mul_nonneg (mul_nonneg hC (exp_pos _).le) hB,?_⟩
  intro z f
  let g := fun k : OSFourSpace => exp (-1*‖k+z‖)
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hi : Integrable (fun k : NormalReciprocalLattice b => g k) Measure.count :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp (H z).1
  have hsum := integrable_count_iff.mp hi
  have hg (k : NormalReciprocalLattice b) : ‖g k‖=g k := Real.norm_of_nonneg (exp_pos _).le
  simp_rw [hg] at hsum
  have hpt (k : NormalReciprocalLattice b) : f k ≤ (C*exp a⁻¹)*g k := by
    let x := ‖(k:OSFourSpace)+z‖
    have h : 2*x ≤ a*x^2 + a⁻¹ := by
      apply (le_of_mul_le_mul_left (a := a) _ ha)
      nlinarith [sq_nonneg (a*x-1),mul_inv_cancel₀ ha.ne']
    have hx := (le_add_of_nonneg_right zero_le_one : x≤x+1).trans (Real.add_one_le_exp x)
    have h₁ := mul_le_mul_of_nonneg_right hx (exp_pos (-a*x^2)).le
    rw [←exp_add] at h₁
    have h₂ : exp (x+ -a*x^2) ≤ exp a⁻¹*exp (-1*x) := by rw [←exp_add]; exact exp_le_exp.mpr (by linarith)
    calc
      liftSize σ ((k:OSFourSpace)+z) = C*(x*exp (-a*x^2)) := by rw [liftSize,density_eq]; dsimp [x,a,C]; ring
      _ ≤ C*(exp a⁻¹*exp (-1*x)) := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by dsimp [C]; positivity)
      _ = _ := by dsimp only [x,g]; ring

  have hmajor := hsum.mul_left (C*exp a⁻¹)
  have hs := hmajor.of_nonneg_of_le (fun k => div_nonneg (mul_nonneg (norm_nonneg _) (density_pos hσ _).le) (sq_nonneg _)) hpt
  refine ⟨hs,(hs.tsum_le_tsum hpt hmajor).trans ?_⟩
  rw [tsum_mul_left]
  have hbase := integral_countable' hi
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] at hbase
  rw [←hbase]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (exp_pos _).le)
  exact (integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable).symm.trans_le (H z).2

theorem lift_sum (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (z : OSFourSpace) :
    Summable (fun k : NormalReciprocalLattice b => liftSize σ ((k:OSFourSpace)+z)) :=
  ((uniform_lift_sum b hσ).choose_spec.2 z).1

private theorem finite_diagonal {I E : Type*} [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → E) (S : Finset I) :
    (∑ i∈S, ‖v i‖^2) ≤ ‖∑ i∈S, v i‖^2 +
      ∑ i∈S, ∑ j∈S, if j=i then 0 else ‖v i‖*‖v j‖ := by
  rw [←real_inner_self_eq_norm_sq,sum_inner,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i hi
  rw [inner_sum,←Finset.sum_add_distrib]
  calc
    _ = ∑ j∈S, (if j=i then ‖v i‖^2 else 0) := by simp [hi]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => by
      by_cases h : j=i
      · simp [h,real_inner_self_eq_norm_sq]
      · simp only [h,if_false]; linarith [abs_real_inner_le_norm (v i) (v j), neg_le_abs ⟪v i,v j⟫])

theorem diagonal_le_sum_cross {I E : Type*} [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : I → E) (hs : Summable fun i => ‖v i‖) :
    (∑' i, ‖v i‖^2) ≤ ‖∑' i, v i‖^2 +
      ∑' i, ∑' j, if j=i then 0 else ‖v i‖*‖v j‖ := by
  let c := ∑' i, ‖v i‖
  let f := fun i j => if j=i then 0 else ‖v i‖*‖v j‖
  have hnon (i j) : 0≤f i j := by dsimp [f]; split <;> positivity
  have hle (i j) : f i j ≤ ‖v i‖*‖v j‖ := by dsimp [f]; split <;> first | exact le_rfl | positivity
  have hj (i) := (hs.mul_left ‖v i‖).of_nonneg_of_le (hnon i) (hle i)
  have hi : Summable (fun i => ∑' j,f i j) := by
    apply (hs.mul_right c).of_nonneg_of_le (fun i => tsum_nonneg (hnon i))
    intro i
    exact ((hj i).tsum_le_tsum (hle i) (hs.mul_left _)).trans_eq tsum_mul_left
  have hsq : Summable (fun i => ‖v i‖^2) := by
    apply (hs.mul_right c).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hs.le_tsum i (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  apply le_of_tendsto_of_tendsto' hsq.hasSum ((hs.of_norm.hasSum.norm.pow 2).add_const (∑' i, ∑' j, f i j))
  intro S
  apply (finite_diagonal v S).trans (add_le_add_left _ _)
  apply (Finset.sum_le_sum (fun i _ => (hj i).sum_le_tsum S (fun j _ => hnon i j))).trans
  exact hi.sum_le_tsum S (fun i _ => tsum_nonneg (hnon i))

end UV.HeatLinkMarks
