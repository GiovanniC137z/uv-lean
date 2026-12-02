import UV.ResidualCoercivity

/-! The explicit selected-basis certificate from
`eq:signed-linear-basis-certificate`. The smallest singular value is defined
by its variational characterization on the actual scalar Euclidean unit
sphere. Its lower-bound property and positivity for an invertible matrix are
proved, then lifted to the four-component routing. No coercivity conclusion
or row-operator bound is supplied as a premise. -/

noncomputable section
open Set Metric
open scoped BigOperators Matrix

namespace UV

/-- Variational smallest singular value of a real finite matrix. -/
def residualSmallestSingularValue {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin L) => ‖Matrix.toEuclideanLin A x‖) ''
    sphere 0 1)

theorem residualSmallestSingularValue_attained {L : ℕ} [NeZero L]
    (A : Matrix (Fin L) (Fin L) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin L), ‖x‖ = 1 ∧
      residualSmallestSingularValue A = ‖Matrix.toEuclideanLin A x‖ := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin L) =>
      ‖Matrix.toEuclideanLin A x‖) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.norm
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin L)) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨x, by simpa using hx, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩ ⟨x, hx, rfl⟩
  · exact le_csInf ⟨_, x, hx, rfl⟩ (fun _ ⟨y, hy, heq⟩ => heq ▸ hmin hy)

theorem residualSmallestSingularValue_nonneg {L : ℕ} [NeZero L]
    (A : Matrix (Fin L) (Fin L) ℝ) : 0 ≤ residualSmallestSingularValue A := by
  obtain ⟨x, _, hx⟩ := residualSmallestSingularValue_attained A
  rw [hx]
  exact norm_nonneg _

theorem residualSmallestSingularValue_lower {L : ℕ}
    (A : Matrix (Fin L) (Fin L) ℝ) (x : EuclideanSpace ℝ (Fin L)) :
    residualSmallestSingularValue A * ‖x‖ ≤ ‖Matrix.toEuclideanLin A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ (Fin L) := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), hnx.ne']
  have hs : residualSmallestSingularValue A ≤ ‖Matrix.toEuclideanLin A u‖ :=
    csInf_le ⟨0, fun _ ⟨y, _, hy⟩ => hy ▸ norm_nonneg _⟩
      ⟨u, by simpa using hu, rfl⟩
  have hm := mul_le_mul_of_nonneg_right hs hnx.le
  simpa [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
    mul_assoc, mul_left_comm, mul_comm, hnx.ne'] using hm

theorem residualSmallestSingularValue_pos {L : ℕ} [NeZero L]
    (A : Matrix (Fin L) (Fin L) ℝ) (hA : A.det ≠ 0) :
    0 < residualSmallestSingularValue A := by
  obtain ⟨x, hx, hs⟩ := residualSmallestSingularValue_attained A
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hA))
  rw [hs]
  apply norm_pos_iff.mpr
  intro hzero
  have hraw : A *ᵥ WithLp.ofLp x = A *ᵥ 0 := by
    simpa using congrArg WithLp.ofLp hzero
  have hxzero : x = 0 := by
    apply WithLp.ofLp_injective 2
    exact hinj hraw
  simp [hxzero] at hx

/-- The Euclidean length of the original routing row. -/
def residualRowNorm {I : Type*} {L : ℕ} (C : Matrix I (Fin L) ℝ) (i : I) : ℝ :=
  ‖(WithLp.toLp 2 (C i) : EuclideanSpace ℝ (Fin L))‖

theorem residual_coordinate_norm_sq {L : ℕ}
    (k : EuclideanSpace ℝ (Fin L × Fin 4)) :
    (∑ ν : Fin 4, ‖(WithLp.toLp 2 (fun j : Fin L => k (j, ν)) :
      EuclideanSpace ℝ (Fin L))‖ ^ 2) = ‖k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Cauchy--Schwarz gives the source's sharp Euclidean row budget on all four
momentum components simultaneously. -/
theorem residualRouting_row_bound {I : Type*} {L : ℕ}
    (C : Matrix I (Fin L) ℝ) (i : I)
    (k : EuclideanSpace ℝ (Fin L × Fin 4)) :
    ‖residualRouting C i k‖ ≤ residualRowNorm C i * ‖k‖ := by
  have hs : ‖residualRouting C i k‖ ^ 2 ≤ residualRowNorm C i ^ 2 * ‖k‖ ^ 2 := by
    have hν (ν : Fin 4) : (∑ j, C i j * k (j, ν)) ^ 2 ≤
        residualRowNorm C i ^ 2 *
          ‖(WithLp.toLp 2 (fun j : Fin L => k (j, ν)) : EuclideanSpace ℝ (Fin L))‖ ^ 2 := by
      simpa only [residualRowNorm, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply,
        Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => C i j) (fun j => k (j, ν))
    calc
      _ = ∑ ν : Fin 4, (∑ j, C i j * k (j, ν)) ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, residualRouting_component, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ ν : Fin 4, residualRowNorm C i ^ 2 *
          ‖(WithLp.toLp 2 (fun j : Fin L => k (j, ν)) : EuclideanSpace ℝ (Fin L))‖ ^ 2 :=
        Finset.sum_le_sum (fun ν _ => hν ν)
      _ = _ := by rw [← Finset.mul_sum, residual_coordinate_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by simpa only [mul_pow] using hs)

/-- The scalar smallest singular value controls the selected four-vector
block; the sum of selected line norms dominates its Euclidean norm. -/
theorem residual_selected_block_lower {I : Type*} {L : ℕ} [NeZero L]
    (C : Matrix I (Fin L) ℝ) (s : Fin L ↪ I)
    (k : EuclideanSpace ℝ (Fin L × Fin 4)) :
    residualSmallestSingularValue (C.submatrix s id) * ‖k‖ ≤
      ∑ j, ‖residualRouting C (s j) k‖ := by
  let A := C.submatrix s id
  let σ := residualSmallestSingularValue A
  have hσ : 0 ≤ σ := residualSmallestSingularValue_nonneg A
  have hν (ν : Fin 4) : σ ^ 2 *
      ‖(WithLp.toLp 2 (fun j : Fin L => k (j, ν)) : EuclideanSpace ℝ (Fin L))‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin A (WithLp.toLp 2 (fun j : Fin L => k (j, ν)))‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (mul_nonneg hσ (norm_nonneg _)) (norm_nonneg _)).mpr
        (residualSmallestSingularValue_lower A
          (WithLp.toLp 2 (fun j : Fin L => k (j, ν))))
  have hsq : (σ * ‖k‖) ^ 2 ≤ (∑ j, ‖residualRouting C (s j) k‖) ^ 2 := by
    calc
      _ = ∑ ν : Fin 4, σ ^ 2 *
          ‖(WithLp.toLp 2 (fun j : Fin L => k (j, ν)) : EuclideanSpace ℝ (Fin L))‖ ^ 2 := by
        rw [← Finset.mul_sum, residual_coordinate_norm_sq, mul_pow]
      _ ≤ ∑ ν : Fin 4,
          ‖Matrix.toEuclideanLin A (WithLp.toLp 2 (fun j : Fin L => k (j, ν)))‖ ^ 2 :=
        Finset.sum_le_sum (fun ν _ => hν ν)
      _ = ∑ j, ‖residualRouting C (s j) k‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_apply, PiLp.toLp_apply,
          Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq,
          residualRouting_component, Real.norm_eq_abs, sq_abs]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg hσ (norm_nonneg _))
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mp hsq

theorem residual_signed_selected_sum {I : Type*} [Fintype I]
    (h f b : I → ℝ) (S : Finset I) {hstar : ℝ}
    (hstar0 : 0 ≤ hstar) (hf : ∀ i, 0 ≤ f i) (hfb : ∀ i, f i ≤ b i)
    (hselected : ∀ i ∈ S, hstar ≤ h i) :
    hstar * ∑ i ∈ S, f i -
      ∑ i ∈ Finset.univ.filter (fun i => h i < 0), |h i| * b i ≤
        ∑ i, h i * f i := by
  classical
  have hi (i : I) : (if i ∈ S then hstar * f i else 0) -
      (if h i < 0 then |h i| * b i else 0) ≤ h i * f i := by
    by_cases hsi : i ∈ S
    · have hh : 0 ≤ h i := hstar0.trans (hselected i hsi)
      simp only [hsi, if_true, not_lt.mpr hh, if_false, sub_zero]
      exact mul_le_mul_of_nonneg_right (hselected i hsi) (hf i)
    · by_cases hh : h i < 0
      · simp only [hsi, if_false, hh, if_true, abs_of_neg hh, zero_sub]
        nlinarith [mul_le_mul_of_nonpos_left (hfb i) hh.le]
      · simp only [hsi, if_false, hh, sub_zero]
        exact mul_nonneg (le_of_not_gt hh) (hf i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simpa only [Finset.sum_sub_distrib, Fintype.sum_ite_mem,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum] using hs

/-- The exact homogeneous certificate of
`eq:signed-linear-basis-certificate`, with the minimum selected residual
represented by any common lower bound `hstar ≥ 0`. Taking the finite minimum
gives the displayed source constant verbatim. -/
theorem signed_linear_basis_certificate {I : Type*} [Fintype I]
    {L : ℕ} [NeZero L] (C : Matrix I (Fin L) ℝ) (h : I → ℝ)
    (s : Fin L ↪ I) {hstar : ℝ} (hstar0 : 0 ≤ hstar)
    (hselected : ∀ j, hstar ≤ h (s j))
    (k : EuclideanSpace ℝ (Fin L × Fin 4)) :
    (hstar * residualSmallestSingularValue (C.submatrix s id) -
      ∑ i ∈ Finset.univ.filter (fun i => h i < 0), |h i| * residualRowNorm C i) * ‖k‖ ≤
        ∑ i, h i * ‖residualRouting C i k‖ := by
  classical
  have hs := residual_signed_selected_sum h (fun i => ‖residualRouting C i k‖)
    (fun i => residualRowNorm C i * ‖k‖) (Finset.univ.map s) hstar0
    (fun i => norm_nonneg _) (fun i => residualRouting_row_bound C i k) (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hselected j)
  have hblock := mul_le_mul_of_nonneg_left (residual_selected_block_lower C s k) hstar0
  simp only [Finset.sum_map, ← mul_assoc, ← Finset.sum_mul] at hs
  nlinarith

/-- A positive computed certificate discharges the source's signed
unit-sphere premise, allowing negative residual coefficients. -/
theorem signed_linear_sphere_of_basis_certificate {I : Type*} [Fintype I]
    {L : ℕ} [NeZero L] (C : Matrix I (Fin L) ℝ) (h : I → ℝ)
    (s : Fin L ↪ I) {hstar : ℝ} (hstar0 : 0 ≤ hstar)
    (hselected : ∀ j, hstar ≤ h (s j))
    (hmargin : 0 < hstar * residualSmallestSingularValue (C.submatrix s id) -
      ∑ i ∈ Finset.univ.filter (fun i => h i < 0), |h i| * residualRowNorm C i) :
    ∀ k : EuclideanSpace ℝ (Fin L × Fin 4), ‖k‖ = 1 →
      0 < ∑ i, h i * ‖residualRouting C i k‖ := by
  intro k hk
  have hc := signed_linear_basis_certificate C h s hstar0 hselected k
  rw [hk, mul_one] at hc
  exact hmargin.trans_le hc

/-- The literal finite minimum of the selected residuals. -/
def residualSelectedMinimum {I : Type*} {L : ℕ} [NeZero L]
    (h : I → ℝ) (s : Fin L ↪ I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => h (s j))

theorem residualSelectedMinimum_le {I : Type*} {L : ℕ} [NeZero L]
    (h : I → ℝ) (s : Fin L ↪ I) (j : Fin L) :
    residualSelectedMinimum h s ≤ h (s j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem residualSelectedMinimum_pos {I : Type*} {L : ℕ} [NeZero L]
    (h : I → ℝ) (s : Fin L ↪ I) (hselected : ∀ j, 0 < h (s j)) :
    0 < residualSelectedMinimum h s :=
  (Finset.lt_inf'_iff _).mpr (fun j _ => hselected j)

/-- The signed residual's actual unit-sphere minimum `gamma_h`. -/
def residualLinearMargin {I : Type*} [Fintype I] {L : ℕ}
    (C : Matrix I (Fin L) ℝ) (h : I → ℝ) : ℝ :=
  sInf ((fun k : EuclideanSpace ℝ (Fin L × Fin 4) =>
    ∑ i, h i * ‖residualRouting C i k‖) '' sphere 0 1)

theorem residualLinearMargin_attained {I : Type*} [Fintype I]
    {L : ℕ} [NeZero L] (C : Matrix I (Fin L) ℝ) (h : I → ℝ) :
    ∃ k : EuclideanSpace ℝ (Fin L × Fin 4), ‖k‖ = 1 ∧
      residualLinearMargin C h = ∑ i, h i * ‖residualRouting C i k‖ := by
  have hc : Continuous (fun k : EuclideanSpace ℝ (Fin L × Fin 4) =>
      ∑ i, h i * ‖residualRouting C i k‖) := by fun_prop
  obtain ⟨k, hk, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin L × Fin 4)) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨k, by simpa using hk, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨∑ i, h i * ‖residualRouting C i k‖,
      fun _ ⟨y, hy, heq⟩ => by
        have hval : (∑ i, h i * ‖residualRouting C i k‖) ≤
            ∑ i, h i * ‖residualRouting C i y‖ := hmin hy
        exact heq ▸ hval⟩ ⟨k, hk, rfl⟩
  · exact le_csInf ⟨_, k, hk, rfl⟩ (fun _ ⟨y, hy, heq⟩ => by
      have hval : (∑ i, h i * ‖residualRouting C i k‖) ≤
          ∑ i, h i * ‖residualRouting C i y‖ := hmin hy
      exact heq ▸ hval)

/-- The source formula with both named minima represented literally. The
invertible selected matrix also has a strictly positive least singular value.
Negative rows retain exactly their Euclidean row-norm penalty. -/
theorem signed_linear_basis_certificate_exact {I : Type*} [Fintype I]
    {L : ℕ} [NeZero L] (C : Matrix I (Fin L) ℝ) (h : I → ℝ)
    (s : Fin L ↪ I) (hminor : (C.submatrix s id).det ≠ 0)
    (hselected : ∀ j, 0 < h (s j)) :
    0 < residualSmallestSingularValue (C.submatrix s id) ∧
      residualSelectedMinimum h s * residualSmallestSingularValue (C.submatrix s id) -
        ∑ i ∈ Finset.univ.filter (fun i => h i < 0), |h i| * residualRowNorm C i ≤
          residualLinearMargin C h := by
  refine ⟨residualSmallestSingularValue_pos _ hminor, ?_⟩
  obtain ⟨k, hk, hgamma⟩ := residualLinearMargin_attained C h
  rw [hgamma]
  have hc := signed_linear_basis_certificate C h s
    (residualSelectedMinimum_pos h s hselected).le (residualSelectedMinimum_le h s) k
  simpa only [hk, mul_one] using hc

/-- The same computable margin gives the uniform affine bound needed by
the existing residual graph convergence theorem. -/
theorem signed_linear_affine_basis_certificate {I P : Type*} [Fintype I]
    {L : ℕ} [NeZero L] (C : Matrix I (Fin L) ℝ) (h : I → ℝ)
    (s : Fin L ↪ I) {hstar : ℝ} (hstar0 : 0 ≤ hstar)
    (hselected : ∀ j, hstar ≤ h (s j))
    (R : I → P → EuclideanSpace ℝ (Fin 4)) (b : I → ℝ)
    (hR : ∀ i p, ‖R i p‖ ≤ b i) (p : P)
    (k : EuclideanSpace ℝ (Fin L × Fin 4)) :
    (hstar * residualSmallestSingularValue (C.submatrix s id) -
      ∑ i ∈ Finset.univ.filter (fun i => h i < 0), |h i| * residualRowNorm C i) * ‖k‖ -
        ∑ i, |h i| * b i ≤ ∑ i, h i * ‖residualRouting C i k + R i p‖ :=
  signed_affine_coercivity h (fun i k => residualRouting C i k) R b _
    (signed_linear_basis_certificate C h s hstar0 hselected) hR k p

end UV
