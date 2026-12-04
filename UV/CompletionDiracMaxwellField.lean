import UV.ExpandedFredholmAnalyticMaxwellFamily

/-! The nuclear family for the actual real transverse Maxwell field.

The previously constructed coefficient Hilbert space is only a Gaussian
seed. This module inserts the opposite-momentum reality pairing and the
zero-mode-fixed transverse Maxwell projector into each charged vertex.
The nuclear bound is derived from the integer momentum gap and the two
literal Poisson factors. No trace-class assumption on the physical field
is supplied as a premise.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace UV.ExpandedFredholm

theorem maxwell_nonzero_momentum_gap {p : MaxwellMomentum} (hp : p ≠ 0) :
    1 ≤ ‖maxwellMomentum p‖ := by
  have hcoord : ∃ j, p j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    ext j
    exact h j
  obtain ⟨j, hj⟩ := hcoord
  have h1 : (1 : ℝ) ≤ |(p j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h1.trans (by
    simpa only [maxwellMomentum, PiLp.toLp_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (maxwellMomentum p) j)

theorem maxwell_transverse_entry_bound (p : MaxwellMomentum) (μ ν : Fin 4) :
    |maxwellTransverseEntry p μ ν| ≤ 2 := by
  by_cases hp : p = 0
  · simp [maxwellTransverseEntry, hp]
  have hr : 0 < ‖maxwellMomentum p‖ := lt_of_lt_of_le zero_lt_one
    (maxwell_nonzero_momentum_gap hp)
  have hc (j : Fin 4) : |(p j : ℝ)| ≤ ‖maxwellMomentum p‖ := by
    simpa only [maxwellMomentum, PiLp.toLp_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (maxwellMomentum p) j
  have hq : |(p μ : ℝ) * (p ν : ℝ) / ‖maxwellMomentum p‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖maxwellMomentum p‖),
      div_le_one (sq_pos_of_pos hr)]
    simpa only [pow_two] using mul_le_mul (hc μ) (hc ν) (abs_nonneg _) (norm_nonneg _)
  have hd : |(if μ = ν then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  rw [maxwellTransverseEntry, if_neg hp]
  exact (abs_sub _ _).trans (by linarith only [hd, hq])

theorem maxwell_reality_coefficient_bound (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    ‖maxwellRealityCoefficientMap L p μ x‖ ≤
      Real.exp (L * ‖maxwellMomentum p‖ / 4) * ‖x‖ := by
  have hc (q : MaxwellMomentum) : ‖maxwellCoefficient L q μ x‖ ≤
      Real.exp (L * ‖maxwellMomentum q‖ / 4) * ‖x‖ := by
    rw [maxwellCoefficient, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x (q, μ))
      (Real.exp_nonneg _)
  rw [maxwell_reality_coefficient_apply, norm_div, Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [Complex.norm_conj]
  have hm := hc (-p)
  rw [maxwell_momentum_neg, norm_neg] at hm
  linarith [hc p]

/-- Uniform in every Fourier label, including the prescribed zero mode.
The constant is deliberately elementary; no sharp operator estimate is
needed for absolute nuclear summability. -/
theorem maxwell_transverse_coefficient_bound (L : ℝ) (p : MaxwellMomentum) (μ : Fin 4)
    (x : MaxwellCoefficientSpace) :
    ‖maxwellTransverseCoefficientMap L p μ x‖ ≤
      8 * (Real.exp (L * ‖maxwellMomentum p‖ / 4) * ‖x‖) := by
  by_cases hp : p = 0
  · subst p
    rw [maxwell_transverse_coefficient_zero, norm_zero]
    positivity
  have hr := maxwell_nonzero_momentum_gap hp
  have hb (ν : Fin 4) : |maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖| ≤ 2 := by
    rw [abs_div, abs_of_nonneg (norm_nonneg _)]
    exact (div_le_self (abs_nonneg _) hr).trans (maxwell_transverse_entry_bound p μ ν)
  change ‖∑ ν, (maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖) •
    maxwellRealityCoefficientMap L p ν x‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 4, 2 * (Real.exp (L * ‖maxwellMomentum p‖ / 4) * ‖x‖) := by
      apply Finset.sum_le_sum
      intro ν _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb ν) (maxwell_reality_coefficient_bound L p ν x)
        (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

def maxwellTransverseNuclearVector (L : ℝ) (i : MaxwellNuclearIndex)
    (x : MaxwellCoefficientSpace) : MaxwellSpinorSpace :=
  ((maxwellPoisson L (i.2.2 + i.2.1) * maxwellPoisson L i.2.2 : ℝ) : ℂ) •
    (maxwellTransverseCoefficientMap L i.2.1 i.1.1 x •
      lp.single 2 (i.2.2 + i.2.1) (maxwellGammaBasis i.1.1 i.1.2))

theorem maxwell_transverse_nuclear_vector_bound {L : ℝ} (hL : 0 ≤ L)
    (i : MaxwellNuclearIndex) (x : MaxwellCoefficientSpace) :
    ‖maxwellTransverseNuclearVector L i x‖ ≤
      (8 * maxwellNuclearMajorant L i) * ‖x‖ := by
  have hp := maxwell_poisson_pair_bound hL i.2.1 i.2.2
  have he : maxwellPoisson (L / 2) i.2.1 *
      Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4) = maxwellPoisson (L / 4) i.2.1 := by
    unfold maxwellPoisson
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [maxwellTransverseNuclearVector, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le),
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  calc
    _ ≤ (maxwellPoisson (L / 2) i.2.1 * maxwellPoisson (L / 2) i.2.2) *
        ((8 * (Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4) * ‖x‖)) *
          ‖maxwellGammaBasis i.1.1 i.1.2‖) := by
      apply mul_le_mul hp
      · exact mul_le_mul_of_nonneg_right
          (maxwell_transverse_coefficient_bound L i.2.1 i.1.1 x) (norm_nonneg _)
      · positivity
      · exact mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le
    _ = _ := by
      unfold maxwellNuclearMajorant
      calc
        _ = (8 * ‖maxwellGammaBasis i.1.1 i.1.2‖) *
          ((maxwellPoisson (L / 2) i.2.1 * Real.exp (L * ‖maxwellMomentum i.2.1‖ / 4)) *
            maxwellPoisson (L / 2) i.2.2) * ‖x‖ := by ring
        _ = _ := by rw [he]; ring

private def maxwellTransverseNuclearLinear (L : ℝ) (i : MaxwellNuclearIndex) :
    MaxwellCoefficientSpace →ₗ[ℝ] MaxwellSpinorSpace where
  toFun := maxwellTransverseNuclearVector L i
  map_add' x y := by
    simp [maxwellTransverseNuclearVector, map_add, add_smul, smul_add]
  map_smul' c x := by
    simp only [maxwellTransverseNuclearVector, map_smul, smul_assoc]
    exact smul_comm _ _ _

def maxwellTransverseNuclearMap {L : ℝ} (hL : 0 < L) (i : MaxwellNuclearIndex) :
    MaxwellCoefficientSpace →L[ℝ] MaxwellSpinorSpace :=
  (maxwellTransverseNuclearLinear L i).mkContinuous (8 * maxwellNuclearMajorant L i)
    (maxwell_transverse_nuclear_vector_bound hL.le i)

theorem maxwell_transverse_nuclear_map_summable {L : ℝ} (hL : 0 < L) :
    Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseNuclearMap hL i‖) := by
  apply ((maxwell_nuclear_majorant_summable hL).mul_left 8).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i
  rw [maxwellNuclearLeft, maxwell_basis_norm, one_mul]
  exact (maxwellTransverseNuclearMap hL i).opNorm_le_bound
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (mul_nonneg (norm_nonneg _)
        (mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le)))
    (maxwell_transverse_nuclear_vector_bound hL.le i)

theorem maxwell_transverse_nuclear_family_summable {L : ℝ} (hL : 0 < L)
    (x : MaxwellCoefficientSpace) :
    Summable (fun i => ‖maxwellNuclearLeft i‖ * ‖maxwellTransverseNuclearVector L i x‖) :=
  linear_nuclear_summable maxwellNuclearLeft (maxwellTransverseNuclearMap hL)
    (maxwell_transverse_nuclear_map_summable hL) x

end UV.ExpandedFredholm
