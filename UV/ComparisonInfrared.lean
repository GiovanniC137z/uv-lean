import UV.ComparisonNumerators
import UV.WardLocalIntegrability

/-! Actual massless photon control for the massive-fermion comparison
graphs. The photon is kept massless and routed as the loop momentum. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Topology BigOperators Matrix.Norms.Operator

namespace UV

theorem inverse_norm_sq_integrableOn_closedBall (R : ℝ) :
    IntegrableOn (fun q : DiracMomentum => (‖q‖^2)⁻¹) (closedBall 0 R) := by
  have hg : Integrable (fun q : DiracMomentum => (‖q‖^2)⁻¹*exp (-‖q‖^2)) := by
    have h := massless_gaussian_integrable (d := 0) (b := 1) (by norm_num) (by norm_num)
    have he (q : DiracMomentum) : ‖q‖^(-2 : ℝ) = (‖q‖^2)⁻¹ := by
      rw [Real.rpow_neg (norm_nonneg q), Real.rpow_two]
    simpa only [zero_sub, he, neg_one_mul] using h
  apply (hg.const_mul (exp (R^2))).integrableOn.mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
  have hqR : ‖q‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hq
  have hR : 0 ≤ R := (norm_nonneg q).trans hqR
  have hs : ‖q‖^2 ≤ R^2 := (sq_le_sq₀ (norm_nonneg q) hR).mpr hqR
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = exp (‖q‖^2)*((‖q‖^2)⁻¹*exp (-‖q‖^2)) := by rw [exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (by positivity)

theorem massless_linear_moment_integrable {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Integrable (fun q : DiracMomentum => ‖q‖^((d : ℝ)-2)*exp (-a*‖q‖)) := by
  apply (integrable_fun_norm_addHaar (E := DiracMomentum) volume
    (f := fun r : ℝ => r^((d : ℝ)-2)*exp (-a*r))).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (d : ℝ)+1)
    (by have := Nat.cast_nonneg (α := ℝ) d; linarith) (by norm_num) ha
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
    Real.rpow_one, ← mul_assoc]
  rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr]
  congr 2
  norm_num
  ring

theorem massless_linear_polynomial_integrable {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Integrable (fun q : DiracMomentum => ((1+‖q‖^d)*exp (-a*‖q‖))/(‖q‖^2)) := by
  apply ((massless_linear_moment_integrable ha 0).add
    (massless_linear_moment_integrable ha d)).congr
  have hne : ∀ᵐ q : DiracMomentum, q ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with q hq
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  simp only [Pi.add_apply, Nat.cast_zero]
  rw [Real.rpow_sub hn, Real.rpow_sub hn]
  simp only [Real.rpow_zero, Real.rpow_two, Real.rpow_natCast]
  ring

def comparisonFermionWeight {n : ℕ} (a M : Fin n → ℝ) (m : ℝ)
    (R : Fin n → DiracMomentum) (q : DiracMomentum) : ℝ :=
  ∏ j, kernel (a j) (M j) (‖q+R j‖^2) / (‖q+R j‖^2+m^2)

def comparisonPhotonWeight (a M : ℝ) (q : DiracMomentum) : ℝ :=
  kernel a M (‖q‖^2)/(‖q‖^2)

theorem comparisonFermionWeight_nonneg {n : ℕ} (a M : Fin n → ℝ) (m : ℝ)
    (R : Fin n → DiracMomentum) (q : DiracMomentum) :
    0 ≤ comparisonFermionWeight a M m R q := by
  apply Finset.prod_nonneg
  intro j _
  exact div_nonneg (kernel_pos _ _ _).le (by positivity)

theorem comparisonFermionWeight_measurable {n : ℕ} (a M : Fin n → ℝ) (m : ℝ)
    (R : Fin n → DiracMomentum) : Measurable (comparisonFermionWeight a M m R) := by
  unfold comparisonFermionWeight kernel depthProfile
  fun_prop

theorem comparisonPhotonWeight_measurable (a M : ℝ) : Measurable (comparisonPhotonWeight a M) := by
  unfold comparisonPhotonWeight kernel depthProfile
  fun_prop

theorem comparisonPhotonWeight_bounds {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (q : DiracMomentum) :
    0 ≤ comparisonPhotonWeight a M q ∧ comparisonPhotonWeight a M q ≤ (‖q‖^2)⁻¹ := by
  constructor
  · exact div_nonneg (kernel_pos _ _ _).le (by positivity)
  · simpa only [one_div] using div_le_div_of_nonneg_right
      (kernel_le_one ha hM (sq_nonneg _)) (sq_nonneg ‖q‖)

theorem comparison_kernel_shift_envelope {a : ℝ} (ha : 0 ≤ a) (M : ℝ)
    {B : ℝ} (R q : DiracMomentum) (hR : ‖R‖ ≤ B) :
    kernel a M (‖q+R‖^2) ≤ exp (a*(M+B))*exp (-a*‖q‖) := by
  have h := kernel_upper (M := M) ha (sq_nonneg ‖q+R‖)
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  have ht := norm_sub_le (q+R) R
  rw [add_sub_cancel_right] at ht
  calc
    _ ≤ exp (a*M)*exp (-a*‖q+R‖) := h
    _ ≤ _ := by
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hR)]

theorem comparison_massive_line_bound {a M m : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : 0 < m) (q : DiracMomentum) :
    kernel a M (‖q‖^2)/(‖q‖^2+m^2) ≤ (m^2)⁻¹ := by
  calc
    _ ≤ 1/(‖q‖^2+m^2) :=
      div_le_div_of_nonneg_right (kernel_le_one ha hM (sq_nonneg _)) (by positivity)
    _ ≤ _ := by
      simpa only [one_div] using (one_div_le_one_div_of_le
        (sq_pos_of_pos hm) (le_add_of_nonneg_left (sq_nonneg ‖q‖)))

theorem comparisonFermionWeight_envelope {n : ℕ} (a M : Fin (n+1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin (n+1) → DiracMomentum) {B : ℝ} (hR : ‖R 0‖ ≤ B) (q : DiracMomentum) :
    comparisonFermionWeight a M m R q ≤
      ((m^2)⁻¹^(n+1)*exp (a 0*(M 0+B))) * exp (-a 0*‖q‖) := by
  have hs : kernel (a 0) (M 0) (‖q+R 0‖^2)/(‖q+R 0‖^2+m^2) ≤
      (m^2)⁻¹*(exp (a 0*(M 0+B))*exp (-a 0*‖q‖)) := by
    have hi : (‖q+R 0‖^2+m^2)⁻¹ ≤ (m^2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hm) (le_add_of_nonneg_left (sq_nonneg _))
    have h := mul_le_mul (comparison_kernel_shift_envelope (ha 0) (M 0) (R 0) q hR)
      hi (by positivity) (by positivity)
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hp : (∏ j : Fin n, kernel (a j.succ) (M j.succ) (‖q+R j.succ‖^2) /
      (‖q+R j.succ‖^2+m^2)) ≤ (m^2)⁻¹^n := by
    have h := Finset.prod_le_prod (s := Finset.univ)
      (f := fun j : Fin n => kernel (a j.succ) (M j.succ) (‖q+R j.succ‖^2) /
        (‖q+R j.succ‖^2+m^2)) (g := fun _ : Fin n => (m^2)⁻¹)
      (fun j _ => div_nonneg (kernel_pos _ _ _).le (by positivity))
      (fun j _ => comparison_massive_line_bound (ha j.succ) (hM j.succ) hm (q+R j.succ))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  rw [comparisonFermionWeight, Fin.prod_univ_succ]
  have hp0 : 0 ≤ ∏ j : Fin n, kernel (a j.succ) (M j.succ) (‖q+R j.succ‖^2) /
      (‖q+R j.succ‖^2+m^2) := by
    apply Finset.prod_nonneg
    intro j _
    exact div_nonneg (kernel_pos _ _ _).le (by positivity)
  exact (mul_le_mul hs hp hp0 (by positivity)).trans_eq (by rw [pow_succ]; ring)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem comparison_massive_integrable {n d : ℕ} (a M : Fin (n+1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin (n+1) → DiracMomentum) (N : DiracMomentum → F)
    (hN : AEStronglyMeasurable N) {C : ℝ}
    (hbound : ∀ q, ‖N q‖ ≤ C*(1+‖q‖^d)) :
    Integrable (fun q => comparisonFermionWeight a M m R q • N q) := by
  let A := (m^2)⁻¹^(n+1)*exp (a 0*(M 0+‖R 0‖))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply ((integrable_polynomial_exp (E := DiracMomentum) (μ := volume) ha0 d).const_mul (A*C)).mono'
    ((comparisonFermionWeight_measurable a M m R).aestronglyMeasurable.smul hN)
  filter_upwards with q
  rw [norm_smul, Real.norm_of_nonneg (comparisonFermionWeight_nonneg _ _ _ _ _)]
  have h := mul_le_mul (comparisonFermionWeight_envelope a M ha hM hm R (le_refl _) q)
    (hbound q) (norm_nonneg _) (mul_nonneg hA (exp_nonneg _))
  exact h.trans_eq (by dsimp [A]; ring)

theorem comparison_one_photon_integrable {n d : ℕ} (a M : Fin (n+1) → ℝ)
    (ha : ∀ j, 0 ≤ a j) (ha0 : 0 < a 0) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin (n+1) → DiracMomentum) {ap Mp : ℝ} (hap : 0 ≤ ap) (hMp : 0 ≤ Mp)
    (N : DiracMomentum → F) (hN : AEStronglyMeasurable N) {C : ℝ}
    (hbound : ∀ q, ‖N q‖ ≤ C*(1+‖q‖^d)) :
    Integrable (fun q => (comparisonPhotonWeight ap Mp q * comparisonFermionWeight a M m R q) • N q) := by
  let A := (m^2)⁻¹^(n+1)*exp (a 0*(M 0+‖R 0‖))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply ((massless_linear_polynomial_integrable ha0 d).const_mul (A*C)).mono'
    (((comparisonPhotonWeight_measurable ap Mp).mul
      (comparisonFermionWeight_measurable a M m R)).aestronglyMeasurable.smul hN)
  filter_upwards with q
  have hph := comparisonPhotonWeight_bounds hap hMp q
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hph.1
    (comparisonFermionWeight_nonneg _ _ _ _ _))]
  have hw := mul_le_mul (comparisonFermionWeight_envelope a M ha hM hm R (le_refl _) q)
    (hbound q) (norm_nonneg _) (mul_nonneg hA (exp_nonneg _))
  have h := mul_le_mul hph.2 hw
    (mul_nonneg (comparisonFermionWeight_nonneg _ _ _ _ _) (norm_nonneg _)) (by positivity)
  calc
    _ = comparisonPhotonWeight ap Mp q *
        (comparisonFermionWeight a M m R q * ‖N q‖) := by ring
    _ ≤ _ := h
    _ = _ := by dsimp [A]; ring

end UV
