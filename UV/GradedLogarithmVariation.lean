import UV.GradedExponentialVariation

/-! Nonzero logarithmic variations on an actual local graded logarithm
domain.  A convergent geometric series includes the analytic local-body
case and every finite nilpotent Grassmann body; no logarithmic derivative
formula is assumed. -/

noncomputable section
open scoped BigOperators

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A]
  [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]

theorem summable_geometric_left_inverse {x : A}
    (hs : Summable (fun n : ℕ => x ^ n)) :
    (1 - x) * (∑' n : ℕ, x ^ n) = 1 := by
  have hm := hs.map_tsum (LinearMap.mulLeft ℚ x).toAddMonoidHom
    (continuous_const.mul continuous_id)
  change x * (∑' n : ℕ, x ^ n) = ∑' n : ℕ, x * x ^ n at hm
  simp_rw [← pow_succ'] at hm
  have hsum := hs.tsum_eq_zero_add
  simp only [pow_zero] at hsum
  rw [sub_mul, one_mul, hm, hsum]
  abel

omit [Algebra ℚ A] [T2Space A] [IsTopologicalRing A] in
theorem summable_geometric_of_nilpotent {x : A} (hx : IsNilpotent x) :
    Summable (fun n : ℕ => x ^ n) := by
  obtain ⟨N, hN⟩ := hx
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  exact pow_eq_zero_of_le (by simpa only [Finset.mem_range, not_lt] using hn) hN

variable [Algebra ℂ A] {σ : GradingInvolution A}

omit [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] in
theorem gradedDerivative_local_log_term
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hscalar : ∀ z : ℂ, D.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    {b : A} (hb : σ.parity b = b) (c : ℂ) (n : ℕ) :
    D.d (localBodyLogTerm c b n) =
      (-(algebraMap ℂ A c⁻¹ * b - 1)) ^ n * (algebraMap ℂ A c⁻¹ * D.d b) := by
  let y := algebraMap ℂ A c⁻¹ * b - 1
  have hy : σ.parity y = y := by
    simp only [y, map_sub, map_mul, hparity, hb, map_one]
  have hDy : D.d y = algebraMap ℂ A c⁻¹ * D.d b := by
    simp only [y, map_sub, D.leibniz, hscalar, zero_mul, ite_true,
      hparity, zero_add, gradedDerivative_one, sub_zero]
  have hc : Commute y (D.d y) :=
    hA.commute false y (by simpa [koszulSign] using hy) (D.d y)
  change D.d ((((-1 : ℚ) ^ n) / (n + 1 : ℚ)) • y ^ (n + 1)) = _
  rw [map_smul, gradedDerivative_even_power_succ hA D hy, smul_smul]
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, ← (hc.pow_left n).eq, ← smul_mul_assoc,
    ← smul_pow, neg_one_smul, hDy]

theorem local_body_log_derivative
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hD : Continuous D.d)
    (hscalar : ∀ z : ℂ, D.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    {b : A} (hb : σ.parity b = b) (hunit : IsUnit b) (c : ℂ)
    (hlog : Summable (localBodyLogTerm c b))
    (hgeom : Summable (fun n : ℕ => (-(algebraMap ℂ A c⁻¹ * b - 1)) ^ n)) :
    D.d (localBodyLog c b) = Ring.inverse b * D.d b := by
  let y := algebraMap ℂ A c⁻¹ * b - 1
  let G : A := ∑' n : ℕ, (-y) ^ n
  have hterms := hlog.map_tsum D.d.toAddMonoidHom hD
  change D.d (∑' n, localBodyLogTerm c b n) = ∑' n, D.d (localBodyLogTerm c b n) at hterms
  have hder : D.d (localBodyLog c b) = G * (algebraMap ℂ A c⁻¹ * D.d b) := by
    rw [localBodyLog, map_add, hscalar, zero_add, hterms]
    simp_rw [gradedDerivative_local_log_term hA D hscalar hparity hb]
    exact (hgeom.map_tsum (LinearMap.mulRight ℚ (algebraMap ℂ A c⁻¹ * D.d b)).toAddMonoidHom
      (continuous_id.mul continuous_const)).symm
  have hgeomInv : (1 - (-y)) * G = 1 := summable_geometric_left_inverse hgeom
  have hby : algebraMap ℂ A c⁻¹ * b = 1 - (-y) := by
    dsimp only [y]
    abel
  have hmul : b * D.d (localBodyLog c b) = D.d b := by
    rw [hder]
    calc
      b * (G * (algebraMap ℂ A c⁻¹ * D.d b)) =
          (b * G * algebraMap ℂ A c⁻¹) * D.d b := by simp only [mul_assoc]
      _ = (algebraMap ℂ A c⁻¹ * (b * G)) * D.d b := by
        rw [← (Algebra.commutes (R := ℂ) c⁻¹ (b * G))]
      _ = ((algebraMap ℂ A c⁻¹ * b) * G) * D.d b := by simp only [mul_assoc]
      _ = D.d b := by rw [hby, hgeomInv, one_mul]
  apply hunit.mul_left_cancel
  rw [hmul, ← mul_assoc, Ring.mul_inverse_cancel b hunit, one_mul]

/-- The two explicit local logarithm admissibility mechanisms include the
finite Grassmann case without a smallness restriction on its nilpotent part. -/
theorem local_body_log_derivative_nilpotent
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ true)
    (hD : Continuous D.d)
    (hscalar : ∀ z : ℂ, D.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    {b : A} (hb : σ.parity b = b) (hunit : IsUnit b) (c : ℂ)
    (hnil : IsNilpotent (algebraMap ℂ A c⁻¹ * b - 1)) :
    D.d (localBodyLog c b) = Ring.inverse b * D.d b := by
  exact local_body_log_derivative hA D hD hscalar hparity hb hunit c
    (localBodyLogTerm_summable_of_nilpotent hnil)
    (summable_geometric_of_nilpotent hnil.neg)

end UV
