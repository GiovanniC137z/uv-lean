import UV.WindingDiracInsertion

/-! A face-uniform estimate on the actual ordered spin trace. A minimum
over the free momenta controls the entire heat factor. Summing the
translated radial moments avoids choosing a measurable minimizing index. -/

noncomputable section
open MeasureTheory Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator SchwartzMap ENNReal

namespace UV.ChargedWord

variable {n r : ℕ}

def radial (d : ℕ) (t : ℝ) (k : OSFourSpace) := ‖k‖ ^ d * exp (-t * ‖k‖ ^ 2)
def moment (d : ℕ) := π ^ (2:ℕ) * Gamma ((4+(d:ℝ))/2) / Gamma 2
def exponent (d : ℕ) : ℝ := -(4 + (d:ℝ)) / 2

theorem radial_value (d : ℕ) {t : ℝ} (ht : 0 < t) (p : OSFourSpace) :
    (∫⁻ k, ENNReal.ofReal (radial d t (k+p))) =
      ENNReal.ofReal (moment d) * ENNReal.ofReal (t ^ exponent d) := by
  have hi : Integrable (radial d t) := by
    simpa only [rpow_natCast] using finite_dimensional_radial_gaussian_integrable
      (E := OSFourSpace) (Nat.cast_nonneg d) ht
  have hp : 0 ≤ moment d := by
    unfold moment
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Gamma_pos_of_pos (by positivity)).le)
      (Gamma_pos_of_pos (by norm_num)).le
  rw [lintegral_add_right_eq_self (fun k => ENNReal.ofReal (radial d t k)),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun k => by unfold radial; positivity)),
    ← ENNReal.ofReal_mul hp]
  congr 1
  have h := finite_dimensional_radial_gaussian_integral (E := OSFourSpace) (Nat.cast_nonneg d) ht
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, rpow_natCast,
    show (4:ℝ)/2 = 2 by norm_num, rpow_two] at h
  unfold radial moment exponent
  rw [h]
  ring

def heat (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    (a : Fin (r+1) → ℝ) (t : ℝ) (k : OSFourSpace) : ℂ :=
  ((exp (-t * ∑ i, a i * ‖k + route q v i‖ ^ 2) : ℝ) : ℂ) * (spin u q v k).trace

def cost (r : ℕ) : ℝ := 4 * (2+8*(r:ℝ))^r * 2^(r-1)

theorem pointwise (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    {a : Fin (r+1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {t : ℝ} (ht : 0 < t) (k : OSFourSpace) :
    ‖heat u q v a t k‖ₑ ≤ ENNReal.ofReal (cost r) * ENNReal.ofReal (budget q ^ r) *
      ∑ i, (ENNReal.ofReal (radial 0 t (k+route q v i)) +
        ENNReal.ofReal (radial r t (k+route q v i))) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖k+route q v i‖ ^ 2) Finset.univ_nonempty
  let y := k+route q v j
  have hy : ‖y‖ ^ 2 ≤ ∑ i, a i * ‖k + route q v i‖ ^ 2 := by
    simpa only [← Finset.sum_mul, hs, one_mul] using Finset.sum_le_sum
      (s := Finset.univ) (fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (ha i))
  apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun _ _ => zero_le _) (Finset.mem_univ j)) (by positivity))
  have hb : 0 < budget q := lt_of_lt_of_le zero_lt_one (budget_ge_one q)
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by unfold cost; positivity),
    ← ENNReal.ofReal_add (by unfold radial; positivity) (by unfold radial; positivity),
    ← ENNReal.ofReal_mul (by unfold cost; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [heat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (by linarith)))
    (spin_bound u q v k j) (norm_nonneg _) (exp_pos _).le).trans
  have hpow := add_pow_le zero_le_one (norm_nonneg y) r
  rw [one_pow] at hpow
  rw [mul_pow, mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num)) (exp_pos _).le).trans
  simp only [radial, cost, y, pow_zero]
  ring_nf
  exact le_rfl

theorem gaussian_bound (u : Axes n) (q : Wave n) (v : Fin r → Block n)
    {a : Fin (r+1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ k, ‖heat u q v a t k‖ₑ) ≤
      ENNReal.ofReal (cost r) * ENNReal.ofReal (budget q ^ r) *
      ((r+1 : ℕ) * (ENNReal.ofReal (moment 0) * ENNReal.ofReal (t ^ exponent 0) +
        ENNReal.ofReal (moment r) * ENNReal.ofReal (t ^ exponent r))) := by
  apply (lintegral_mono (pointwise u q v ha hs ht)).trans
  have hm (i : Fin (r+1)) (d : ℕ) :
      Measurable (fun k => ENNReal.ofReal (radial d t (k+route q v i))) := by
    unfold radial; fun_prop
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_finset_sum _ (fun i _ => (hm i 0).add (hm i r))]
  simp_rw [lintegral_add_left (hm _ 0), radial_value _ ht]
  simp [mul_add]

end UV.ChargedWord
