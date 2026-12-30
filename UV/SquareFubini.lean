import UV.SquareAreaMean

/-! Absolute integrability of the polynomial observables on the full product space. This also supplies the Fubini hypotheses for the conditional expectation. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ}
def Rich (μ : Measure Ω) (f : Ω → ℝ) := ∀ j : ℕ,Integrable (fun z => f z^j) μ

omit [IsFiniteMeasure μ] in
theorem Rich.int (hf : Rich μ f) : Integrable f μ := by simpa using hf 1
theorem constant (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ) : Rich μ (fun _ => c) :=
  fun _ => integrable_const _
omit [IsFiniteMeasure μ] in
theorem Rich.add (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun z => f z+g z) := by
  intro j
  refine (((hf j).norm.add (hg j).norm).const_mul (2^j)).mono'
    (hf.int.aestronglyMeasurable.add hg.int.aestronglyMeasurable |>.pow j) ?_
  filter_upwards with z
  simp only [norm_pow,Pi.add_apply]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _)
  rcases le_total ‖f z‖ ‖g z‖ with h|h
  · apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith : ‖f z‖+‖g z‖≤2*‖g z‖) j)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith : ‖f z‖+‖g z‖≤2*‖f z‖) j)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

omit [IsFiniteMeasure μ] in
theorem Rich.mul (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun z => f z*g z) := by
  intro j
  simp_rw [mul_pow]
  have hf' : MemLp (fun z => f z^j) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hf j).aestronglyMeasurable]
    simp_rw [←pow_mul]
    apply hf
  have hg' : MemLp (fun z => g z^j) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable]
    simp_rw [←pow_mul]
    apply hg
  exact hf'.integrable_mul hg'

theorem Rich.sub (hf : Rich μ f) (hg : Rich μ g) : Rich μ (fun z => f z-g z) := by
  simpa [sub_eq_add_neg] using hf.add ((constant μ (-1)).mul hg)
omit [IsFiniteMeasure μ] in
theorem Rich.sq (hf : Rich μ f) : Rich μ (fun z => f z^2) := by simpa [pow_two] using hf.mul hf

omit [IsFiniteMeasure μ] in
theorem coordinate {U : Ω → V} (hU : MeasurePreserving U μ standard) (i : Fin 4) :
    Rich μ (fun z => U z i) := by
  intro j
  have hi : Integrable (fun x : V => x i^j) standard := by
    simpa [standard] using osPolynomial_integrable (fun _ : Fin 4 => 1) (X i ^ j)
  exact hU.integrable_comp_of_integrable hi

omit [IsFiniteMeasure μ] in
theorem joint {U W : Ω → V} (hU : MeasurePreserving U μ standard)
    (hW : MeasurePreserving W μ standard) : Rich μ (fun z => dot (U z) (W z)) := by
  have s i := (coordinate hU i).mul (coordinate hW i)
  simpa [dot,Fin.sum_univ_succ] using (s 0).add ((s 1).add ((s 2).add (s 3)))

end UV.ClosedSquare
