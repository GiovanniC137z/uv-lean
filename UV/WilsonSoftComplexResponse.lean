import UV.CompletionWilsonSoftLogLimit

/-! The uniform fixed-length Wilson estimate for the full complex mixed derivative.
The cutoff only retains exchanges whose two shifted momenta both occur.
The contact and its restoring principal trace are combined before summation. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter Finset
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open scoped Topology Matrix.Norms.L2Operator
namespace UV.WilsonSoft

def softComplexHessian {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ) (h : Fin 4 → ℝ)
    (j : Fin 4) (q : TorusMode) : ℂ :=
  deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
    (softNonlinearWeight hR M w e h j q (x,y) /
      softNonlinearWeight hR M w e h j q (0,0))) 0) 0

/-- Before dividing by the physical four-volume, the full mixed derivative
equals the absolutely summable complex remainder minus the restored contact. -/
theorem soft_complex_hessian_series {R M w : ℝ} (hR : 1 ≤ R) (hw : 0 ≤ w)
    (hm : 8 * (1+w) ≤ M) (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i ∈ Icc (1:ℝ) 2)
    (j : Fin 4) (q : TorusMode) (hq : q j = 0) :
    softComplexHessian hR M w e h j q =
      (∑' k, remainderTerms R M w e h j q k) -
      ((4 * e^2 * w * (h j)^2 * (2*π*R)^4 * boxKernel R (h j) / M : ℝ) : ℂ) := by
  let S := boxLine R M w h
  let T := fun n (k : TorusMode) => linkMode j w ((k j : ℝ)/R) (h j) e n
  let A := fun k => S k * T 1 k
  let C := fun k => S k * T 2 k
  let P := fun k => (softPrincipalInverse R M k • (1 : DiracMatrix)) * T 2 k
  have hM : 0<M := by linarith
  obtain ⟨_,_,budget⟩ := reference_exchange_budget
  let a := referenceLine R
  let c := 4*(1+w)*|e|/M
  have cn : 0≤c := by dsimp [c]; positivity
  have an (k : TorusMode) : 0≤a k := by dsimp [a,referenceLine]; positivity
  have hop (k : TorusMode) : ‖A k‖≤c*a k := by
    have b := (norm_mul_le (S k) (T 1 k)).trans (mul_le_mul (boxLine_bounds (R:=R) hM hw hm h hh k).1
      (linkMode_bound j hw (hh j) e ((k j:ℝ)/R) 1) (norm_nonneg _) (by exact div_nonneg (mul_nonneg (by norm_num) (an k)) hM.le))
    apply b.trans_eq
    dsimp [c,a]
    ring
  have x : Summable (fun k => ((A k)*(A (k+q))).trace) := by
    apply ((budget hR q).1.mul_left (4*c^2)).of_norm_bounded
    intro k
    apply (wilson_trace_le_opnorm _).trans
    apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hop k) (hop (k+q)) (norm_nonneg _) (mul_nonneg cn (an k)))) (by norm_num : (0:ℝ)≤4)).trans_eq
    dsimp [a]
    ring
  have eq (k : TorusMode) : (A k*A (k+q)).trace-(C k-P k).trace=remainderTerms R M w e h j q k := by
    dsimp only [A,C,P,S,T,remainderTerms,softPrincipalInverse]
    rw [←sub_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨K,_,ub⟩ := actual_remainder_budget hw
  have u := (ub hR hm e h hh j q).1.of_norm
  have csum : Summable (fun k => (C k-P k).trace) := by
    apply (x.sub u).congr
    intro k
    rw [←eq]
    abel
  let contact : ℂ := ((4 * e^2 * w * (h j)^2 * (2*π*R)^4 * boxKernel R (h j) / M : ℝ) : ℂ)
  have hsum := (x.hasSum.comp (exchange_exhaustion q)).sub csum.hasSum
  have htarget := (hsum.sub_const contact)
  rw [← x.tsum_sub csum] at htarget
  simp_rw [eq] at htarget
  apply tendsto_nhds_unique (soft_nonlinear_log_mixed_sections hR hw hm e h hh j q)
  apply htarget.congr
  intro s
  rw [soft_restored_cut_log_hessian hR hw hm e h hh j q s,
    soft_actual_finite_physical_hessian hR hw hm e h hh j q hq s,
    soft_mark_mode_section hR M w e h j 2 0 (by rfl) s, neg_zero, soft_shifted_mode_trace]
  change (∑ k ∈ s.filter (fun k => k+q ∈ s), (A k*A (k+q)).trace) -
      (∑ k ∈ s, (C k-P k).trace) - contact =
    ((∑ k : s, if k.val+q ∈ s then (A k.val*A (k.val+q)).trace else 0) -
      (∑ k : s, (C k.val).trace)) +
      (∑ k : s, (softPrincipalInverse R M k.val • T 2 k.val).trace) - contact
  simp only [sum_filter, sum_coe_sort s (fun k => if k+q∈s then (A k*A (k+q)).trace else 0),
    sum_coe_sort s (fun k => (C k).trace),
    sum_coe_sort s (fun k => (softPrincipalInverse R M k • T 2 k).trace),
    Matrix.trace_sub, sum_sub_distrib, P, Matrix.smul_mul, one_mul]
  abel

/-- The error estimate is in complex modulus. It controls both components
of the Hessian obtained from the two independent complex amplitudes. -/
theorem soft_complex_response_estimate {w : ℝ} (hw : 0 ≤ w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R M : ℝ} (hR : 1 ≤ R), 8 * (1+w) ≤ M →
      ∀ (e : ℝ) (h : Fin 4 → ℝ), (∀ i, h i ∈ Icc (1:ℝ) 2) →
      ∀ (j : Fin 4) (q : TorusMode), q j = 0 →
      ‖softComplexHessian hR M w e h j q / ((2*π*R : ℝ) : ℂ)^4 +
        ((4 * e^2 * w * (h j)^2 / M * boxKernel R (h j) : ℝ) : ℂ)‖ ≤ B * e^2 / M^2 := by
  obtain ⟨B, hB, hb⟩ := actual_remainder_budget hw
  refine ⟨B,hB,?_⟩
  intro R M hR hm e h hh j q hq
  have hvol : 0 < (2*π*R)^4 := by have : 0 < R := zero_lt_one.trans_le hR; positivity
  let V := (2*π*R)^4
  let c := 4*e^2*w*(h j)^2/M * boxKernel R (h j)
  have hc : 4*e^2*w*(h j)^2*(2*π*R)^4*boxKernel R (h j)/M = c * V := by dsimp [c,V]; ring
  rw [soft_complex_hessian_series hR hw hm e h hh j q hq, hc, Complex.ofReal_mul, ← Complex.ofReal_pow]
  change ‖((∑' k, remainderTerms R M w e h j q k) - (c:ℂ)*(V:ℂ)) / (V:ℂ) + (c:ℂ)‖ ≤ _
  rw [sub_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hvol.ne'), sub_add_cancel, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hvol.le]
  exact (div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm (hb hR hm e h hh j q).1) hvol.le).trans
    (hb hR hm e h hh j q).2

open private images_summable from UV.WilsonSoftClosure

/-- The four-dimensional image sum at a general displacement factors into
the one-dimensional Gaussian image sums, with the manuscript's plus sign. -/
theorem box_images_four {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (x : Fin 4 → ℝ) :
    (∑' n : Fin 4 → ℤ, exp (-(∑ i, (x i + 2*π*R*(n i : ℝ))^2) / (4*t))) =
      ∏ i, images R t (x i) := by
  let f (i : Fin 4) (k : ℤ) := exp (-((2*π*R*(k:ℝ) - x i)^2 / (4*t)))
  have hf (i : Fin 4) : Integrable (f i) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [f, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using images_summable hR ht (x i)
  have one (i : Fin 4) : ∫ k : ℤ, f i k ∂Measure.count = images R t (x i) := by
    rw [integral_countable' (hf i)]
    simp [images, f]
  have hpi : Measure.pi (fun _ : Fin 4 => (Measure.count : Measure ℤ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro k
    rw [← Set.univ_pi_singleton k, Measure.pi_pi, Set.univ_pi_singleton]
    simp
  have hp := Integrable.fintype_prod hf
  rw [hpi] at hp
  calc
    _ = ∑' n : Fin 4 → ℤ, ∏ i, f i (-n i) := by
      apply tsum_congr
      intro n
      rw [← Real.exp_sum]
      congr 1
      simp only [Int.cast_neg, ← Finset.sum_neg_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑' n : Fin 4 → ℤ, ∏ i, f i (n i) :=
      (Equiv.neg (Fin 4 → ℤ)).tsum_eq (fun n => ∏ i, f i (n i))
    _ = ∫ n : Fin 4 → ℤ, ∏ i, f i (n i) ∂Measure.count := by
      rw [integral_countable' hp]
      simp
    _ = _ := by rw [← hpi, integral_fintype_prod_eq_prod]; simp_rw [one]

/-- Position-space heat representation. The application below evaluates it
at nonzero link displacements in the physical box. -/
def periodizedBoxKernel (R : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), t * exp (-t) *
    ((∑' n : Fin 4 → ℤ, exp (-(∑ i, (x i + 2*π*R*(n i:ℝ))^2) / (4*t))) / (4*π*t)^2)

/-- At the physical displacement h eⱼ this is exactly the periodized
four-dimensional heat integral in the soft-response equation. -/
theorem boxKernel_axis_images {R : ℝ} (hR : 0 < R) (h : ℝ) (j : Fin 4) :
    boxKernel R h = periodizedBoxKernel R (Pi.single j h) := by
  unfold periodizedBoxKernel
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [box_images_four hR ht, Fin.prod_univ_succAbove _ j]
  simp [boxHeat, Fin.succAbove_ne]

/-- The manuscript's fixed-history display, with the literal image kernel at
hⱼ eⱼ, a common error constant and the volume of a torus of period 2πR. -/
theorem soft_periodized_response_estimate {w : ℝ} (hw : 0 ≤ w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R M : ℝ} (hR : 1 ≤ R), 8 * (1+w) ≤ M →
      ∀ (e : ℝ) (h : Fin 4 → ℝ), (∀ i, h i ∈ Icc (1:ℝ) 2) →
      ∀ (j : Fin 4) (q : TorusMode), q j = 0 →
      ‖softComplexHessian hR M w e h j q / ((2*π*R : ℝ) : ℂ)^4 +
        ((4 * e^2 * w * (h j)^2 / M * periodizedBoxKernel R (Pi.single j (h j)) : ℝ) : ℂ)‖
        ≤ B * e^2 / M^2 := by
  obtain ⟨B, hB, hb⟩ := soft_complex_response_estimate hw
  refine ⟨B, hB, ?_⟩
  intro R M hR hm e h hh j q hq
  rw [← boxKernel_axis_images (zero_lt_one.trans_le hR)]
  exact hb hR hm e h hh j q hq

end UV.WilsonSoft
