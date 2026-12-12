import UV.VariationFinishBRST

/-! Evaluating the semigroup bounds in the actual L² operator norm and
computing the contact of a two-parameter matrix family. The spectral
basis is chosen at the evaluation point only. -/
noncomputable section
open MeasureTheory Set Filter Matrix Real
open scoped Topology Matrix.Norms.L2Operator
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_bound {f : ι → ℝ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, |f i| ≤ C) :
    ‖diag f‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound (f := (toEuclideanLin (diag f)).toContinuousLinearMap) hc ?_
  intro x
  change ‖toEuclideanLin (diag f) x‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [toEuclideanLin_apply,diag]
  change ‖(diagonal (fun i => (f i:ℂ)) *ᵥ x.ofLp) i‖ ^ 2 ≤ _
  rw [mulVec_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (sq_nonneg _)

theorem diagonal_gap {f : ι → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) :
    Gap (diag f) a := by
  intro r hr
  rw [heat_diag]
  apply diagonal_bound (exp_pos _).le
  intro i
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  exact mul_le_mul_of_nonpos_left (h i) (neg_nonpos.mpr hr)

theorem transfer_contraction {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (M : ℝ) :
    Contractive (heat (shift M (diag (fun i => √(x i+M^2))))) := by
  have h (i : ι) : 0 ≤ rate M (x i) :=
    sub_nonneg.mpr (le_sqrt_of_sq_le (le_add_of_nonneg_left (hx i)))
  have eq : shift M (diag (fun i => √(x i+M^2))) = diag (fun i => rate M (x i)) := by
    rw [shift,diag,← Matrix.diagonal_one,← diagonal_smul,diagonal_sub]
    simp [diag,rate,Complex.real_smul]
  intro t ht
  rw [eq]
  simpa using (diagonal_gap (f := fun i => rate M (x i)) h t ht)

/-- The derivative being bounded is the mixed derivative of the actual
matrix exponential, taken by varying the second directional derivative
in the first direction. No inequality is assumed away from the base point. -/
theorem matrix_contact {A : ℝ → ℝ → MatrixC ι} {x : ι → ℝ} {V : ℝ → MatrixC ι}
    {U W : MatrixC ι} {M r a b : ℝ} (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i)
    (hd : A a b = diag (fun i => √(x i+M^2)))
    (hu : HasDerivAt (fun s => A s b) U a)
    (hv : ∀ᶠ s in 𝓝 a, HasDerivAt (A s) (V s) b)
    (hw : HasDerivAt V W a) :
    let P := fun s t => heat (shift M (A s t)) r
    ∃ D, HasDerivAt (fun s => deriv (P s) b) D a ∧
      ‖D‖ ≤ r * ‖W‖ + r^2 * ‖U‖ * ‖V a‖ := by
  intro P
  have h := mixed_derivative (hu.sub_const (M • (1 : MatrixC ι))) hw r
  have hp : Contractive (heat (shift M (A a b))) := by
    rw [hd]
    exact transfer_contraction hx M
  refine ⟨_, h.congr_of_eventuallyEq ?_,contact_bound hp U (V a) W hr⟩
  filter_upwards [hv] with s hs
  exact (duhamel (hs.sub_const (M • (1 : MatrixC ι))) r).deriv

/-- At the massless zero mode the coincident-eigenvalue derivative
cannot be inserted as a finite number for positive readout depth. -/
theorem zero_mode {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ¬HasDerivWithinAt (transfer 0 r) c (Ici 0) 0 := by
  intro h
  have hsq : HasDerivAt (fun u : ℝ => u^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).pow 2
  have hc := h.comp_of_eq 0 (hsq.hasDerivWithinAt (s := Ici 0))
    (fun u _ => show 0 ≤ u^2 from sq_nonneg _) (by simp)
  have he (u : ℝ) (hu : u ∈ Ici (0:ℝ)) :
      exp (-r*u) = transfer 0 r (u^2) := by
    simp [transfer,rate,sqrt_sq hu]
  have hd : HasDerivWithinAt (fun u : ℝ => exp (-r*u)) (c*0) (Ici 0) 0 :=
    hc.congr he (he 0 left_mem_Ici)
  have hh := (((hasDerivAt_id' (0:ℝ)).const_mul (-r)).exp).hasDerivWithinAt (s := Ici 0)
  have hu := uniqueDiffOn_Ici (0:ℝ) 0 (left_mem_Ici)
  have ht := (hd.derivWithin hu).symm.trans (hh.derivWithin hu)
  simp at ht
  exact hr.ne ht.symm

end UV.VariationFinish
