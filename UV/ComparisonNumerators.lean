import UV.CliffordWard
import UV.OQEDGraph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Literal ordered Dirac numerator words for the four comparison graphs.
The growth degree is derived from each affine fermion numerator and its
actual routing; constant local vertices do not add momentum degree. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal Matrix.Norms.Operator

namespace UV

def comparisonGammaBound : ℝ := ∑ μ : Fin 4, ‖euclideanGamma μ‖

theorem comparisonGammaBound_nonneg : 0 ≤ comparisonGammaBound :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem diracSlash_operator_norm_bound (q : DiracMomentum) :
    ‖diracSlash q‖ ≤ comparisonGammaBound * ‖q‖ := by
  calc
    _ ≤ ∑ μ : Fin 4, ‖(q μ : ℂ) • euclideanGamma μ‖ := norm_sum_le _ _
    _ ≤ ∑ μ : Fin 4, ‖euclideanGamma μ‖ * ‖q‖ := by
      apply Finset.sum_le_sum
      intro μ _
      rw [norm_smul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le q μ)
        (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem freeDiracNumerator_operator_bound (m : ℝ) (q : DiracMomentum) :
    ‖freeDiracNumerator m q‖ ≤ comparisonGammaBound * ‖q‖ + |m| := by
  calc
    _ ≤ ‖(-Complex.I) • diracSlash q‖ + ‖(m : ℂ) • (1 : DiracMatrix)‖ := norm_add_le _ _
    _ = ‖diracSlash q‖ + |m| := by
      simp only [norm_smul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_one, mul_one]
    _ ≤ _ := add_le_add_right (diracSlash_operator_norm_bound q) _

theorem freeDiracNumerator_routed_bound (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (q R : DiracMomentum) (hR : ‖R‖ ≤ B) :
    ‖freeDiracNumerator m (q+R)‖ ≤
      (comparisonGammaBound*(1+B)+|m|)*(1+‖q‖) := by
  have hs := norm_add_le q R
  have h := freeDiracNumerator_operator_bound m (q+R)
  have hG := comparisonGammaBound_nonneg
  nlinarith [mul_nonneg hG (sub_nonneg.mpr hR),
    mul_nonneg (mul_nonneg hG hB) (norm_nonneg q),
    mul_nonneg (abs_nonneg m) (norm_nonneg q)]

def comparisonNumeratorWord : {n : ℕ} → (Fin (n+1) → DiracMatrix) →
    (Fin n → DiracMomentum) → ℝ → DiracMomentum → DiracMatrix
  | 0, V, _, _, _ => V 0
  | n+1, V, R, m, q =>
      (V 0 * freeDiracNumerator m (q+R 0)) *
        comparisonNumeratorWord (fun j : Fin (n+1) => V j.succ)
          (fun j : Fin n => R j.succ) m q

theorem comparisonNumeratorWord_bound (n : ℕ) (V : Fin (n+1) → DiracMatrix)
    (R : Fin n → DiracMomentum) (m : ℝ) {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hV : ∀ j, ‖V j‖ ≤ K) (hR : ∀ j, ‖R j‖ ≤ B)
    (q : DiracMomentum) :
    ‖comparisonNumeratorWord V R m q‖ ≤
      K^(n+1)*(comparisonGammaBound*(1+B)+|m|)^n*(1+‖q‖)^n := by
  induction n with
  | zero => simpa only [comparisonNumeratorWord, Nat.zero_add, pow_zero, pow_one, mul_one] using hV 0
  | succ n ih =>
    have hC : 0 ≤ comparisonGammaBound*(1+B)+|m| := by
      have := comparisonGammaBound_nonneg
      positivity
    have hi := ih (fun j => V j.succ) (fun j => R j.succ)
      (fun j => hV j.succ) (fun j => hR j.succ)
    calc
      _ ≤ (‖V 0‖ * ‖freeDiracNumerator m (q+R 0)‖) *
          ‖comparisonNumeratorWord (fun j : Fin (n+1) => V j.succ)
            (fun j : Fin n => R j.succ) m q‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (K*((comparisonGammaBound*(1+B)+|m|)*(1+‖q‖))) *
          (K^(n+1)*(comparisonGammaBound*(1+B)+|m|)^n*(1+‖q‖)^n) := by
        exact mul_le_mul (mul_le_mul (hV 0)
          (freeDiracNumerator_routed_bound m hB q (R 0) (hR 0)) (norm_nonneg _) hK)
          hi (norm_nonneg _) (by positivity)
      _ = _ := by simp only [pow_succ]; ring

theorem comparisonNumeratorWord_continuous {n : ℕ} (V : Fin (n+1) → DiracMatrix)
    (R : Fin n → DiracMomentum) (m : ℝ) : Continuous (comparisonNumeratorWord V R m) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun q => (V 0 * freeDiracNumerator m (q+R 0)) *
      comparisonNumeratorWord (fun j : Fin (n+1) => V j.succ)
        (fun j : Fin n => R j.succ) m q)
    have hN : Continuous (fun q : DiracMomentum => freeDiracNumerator m (q+R 0)) := by
      unfold freeDiracNumerator diracSlash
      fun_prop
    exact (continuous_const.mul hN).mul (ih _ _)

theorem one_add_norm_nat_pow_bound (n : ℕ) (q : DiracMomentum) :
    (1+‖q‖)^n ≤ 2^n*(1+‖q‖^n) := by
  by_cases hq : ‖q‖ ≤ 1
  · calc
      _ ≤ (2 : ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · have hq' : 1 ≤ ‖q‖ := le_of_lt (lt_of_not_ge hq)
    calc
      _ ≤ (2*‖q‖)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2^n*‖q‖^n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem comparisonNumeratorWord_polynomial_bound (n : ℕ) (V : Fin (n+1) → DiracMatrix)
    (R : Fin n → DiracMomentum) (m : ℝ) {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hV : ∀ j, ‖V j‖ ≤ K) (hR : ∀ j, ‖R j‖ ≤ B)
    (q : DiracMomentum) :
    ‖comparisonNumeratorWord V R m q‖ ≤
      (K^(n+1)*(comparisonGammaBound*(1+B)+|m|)^n*2^n)*(1+‖q‖^n) := by
  have hC : 0 ≤ K^(n+1)*(comparisonGammaBound*(1+B)+|m|)^n := by
    have := comparisonGammaBound_nonneg
    positivity
  exact (comparisonNumeratorWord_bound n V R m hB hK hV hR q).trans
    ((mul_le_mul_of_nonneg_left (one_add_norm_nat_pow_bound n q) hC).trans_eq (by ring))

def comparisonTrace : DiracMatrix →L[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap

theorem comparisonTrace_apply (A : DiracMatrix) : comparisonTrace A = Matrix.trace A := rfl

def polarizationComparisonNumerator (m : ℝ) (P q : DiracMomentum) (μ ν : Fin 4) : ℂ :=
  Matrix.trace (comparisonNumeratorWord ![euclideanGamma μ, euclideanGamma ν, 1] ![0,P] m q)

def selfEnergyComparisonNumerator (m : ℝ) (P q : DiracMomentum) : DiracMatrix :=
  ∑ μ : Fin 4, comparisonNumeratorWord ![euclideanGamma μ, euclideanGamma μ] ![P] m q

def vertexComparisonNumerator (m : ℝ) (P P' q : DiracMomentum) (ν : Fin 4) : DiracMatrix :=
  ∑ μ : Fin 4, comparisonNumeratorWord
    ![euclideanGamma μ, euclideanGamma ν, euclideanGamma μ] ![P',P] m q

def boxComparisonNumerator (m : ℝ) (R : Fin 4 → DiracMomentum)
    (μ : Fin 4 → Fin 4) (q : DiracMomentum) : ℂ :=
  Matrix.trace (comparisonNumeratorWord
    ![euclideanGamma (μ 0),euclideanGamma (μ 1),euclideanGamma (μ 2),euclideanGamma (μ 3),1] R m q)

def comparisonVertexBound : ℝ := 1+comparisonGammaBound

theorem comparisonVertexBound_pos : 0 < comparisonVertexBound := by
  have := comparisonGammaBound_nonneg
  dsimp [comparisonVertexBound]
  linarith

theorem comparisonGamma_le_vertexBound (μ : Fin 4) :
    ‖euclideanGamma μ‖ ≤ comparisonVertexBound := by
  have h : ‖euclideanGamma μ‖ ≤ comparisonGammaBound :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ μ)
  dsimp only [comparisonVertexBound]
  linarith

theorem comparisonOne_le_vertexBound : ‖(1 : DiracMatrix)‖ ≤ comparisonVertexBound := by
  rw [norm_one]
  exact le_add_of_nonneg_right comparisonGammaBound_nonneg

def comparisonWordConstant (n : ℕ) (B m : ℝ) : ℝ :=
  comparisonVertexBound^(n+1)*(comparisonGammaBound*(1+B)+|m|)^n*2^n

theorem comparisonWordConstant_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (m : ℝ) :
    0 ≤ comparisonWordConstant n B m := by
  have := comparisonVertexBound_pos
  have := comparisonGammaBound_nonneg
  unfold comparisonWordConstant
  positivity

theorem comparisonCanonicalWord_bound {n : ℕ} (V : Fin (n+1) → DiracMatrix)
    (R : Fin n → DiracMomentum) (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ j, ‖V j‖ ≤ comparisonVertexBound) (hR : ∀ j, ‖R j‖ ≤ B) (q : DiracMomentum) :
    ‖comparisonNumeratorWord V R m q‖ ≤ comparisonWordConstant n B m*(1+‖q‖^n) :=
  comparisonNumeratorWord_polynomial_bound n V R m hB comparisonVertexBound_pos.le hV hR q

theorem polarizationComparison_degree_two (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (P q : DiracMomentum) (hP : ‖P‖ ≤ B) (μ ν : Fin 4) :
    ‖polarizationComparisonNumerator m P q μ ν‖ ≤
      (‖comparisonTrace‖*comparisonWordConstant 2 B m)*(1+‖q‖^2) := by
  have hV : ∀ j : Fin 3, ‖(![euclideanGamma μ,euclideanGamma ν,1] : Fin 3 → DiracMatrix) j‖ ≤ comparisonVertexBound := by
    intro j
    fin_cases j
    · exact comparisonGamma_le_vertexBound μ
    · exact comparisonGamma_le_vertexBound ν
    · exact comparisonOne_le_vertexBound
  have hR : ∀ j : Fin 2, ‖(![0,P] : Fin 2 → DiracMomentum) j‖ ≤ B := by
    intro j
    fin_cases j
    · change ‖(0 : DiracMomentum)‖ ≤ B
      simpa only [norm_zero] using hB
    · exact hP
  calc
    _ ≤ ‖comparisonTrace‖*‖comparisonNumeratorWord
        ![euclideanGamma μ,euclideanGamma ν,1] ![0,P] m q‖ := comparisonTrace.le_opNorm _
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (comparisonCanonicalWord_bound _ _ m hB hV hR q) (norm_nonneg _)).trans_eq (by ring)

theorem selfEnergyComparison_degree_one (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (P q : DiracMomentum) (hP : ‖P‖ ≤ B) :
    ‖selfEnergyComparisonNumerator m P q‖ ≤
      (4*comparisonWordConstant 1 B m)*(1+‖q‖) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _μ : Fin 4, comparisonWordConstant 1 B m*(1+‖q‖^1) := by
      apply Finset.sum_le_sum
      intro μ _
      apply comparisonCanonicalWord_bound _ _ m hB
      · intro j; fin_cases j <;> exact comparisonGamma_le_vertexBound μ
      · intro j; fin_cases j; exact hP
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one]; ring

theorem vertexComparison_degree_two (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (P P' q : DiracMomentum) (hP : ‖P‖ ≤ B) (hP' : ‖P'‖ ≤ B) (ν : Fin 4) :
    ‖vertexComparisonNumerator m P P' q ν‖ ≤
      (4*comparisonWordConstant 2 B m)*(1+‖q‖^2) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _μ : Fin 4, comparisonWordConstant 2 B m*(1+‖q‖^2) := by
      apply Finset.sum_le_sum
      intro μ _
      apply comparisonCanonicalWord_bound _ _ m hB
      · intro j; fin_cases j
        · exact comparisonGamma_le_vertexBound μ
        · exact comparisonGamma_le_vertexBound ν
        · exact comparisonGamma_le_vertexBound μ
      · intro j; fin_cases j
        · exact hP'
        · exact hP
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem boxComparison_degree_four (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (R : Fin 4 → DiracMomentum) (hR : ∀ j, ‖R j‖ ≤ B) (μ : Fin 4 → Fin 4) (q : DiracMomentum) :
    ‖boxComparisonNumerator m R μ q‖ ≤
      (‖comparisonTrace‖*comparisonWordConstant 4 B m)*(1+‖q‖^4) := by
  have hV : ∀ j : Fin 5,
      ‖(![euclideanGamma (μ 0),euclideanGamma (μ 1),euclideanGamma (μ 2),euclideanGamma (μ 3),1] : Fin 5 → DiracMatrix) j‖
        ≤ comparisonVertexBound := by
    intro j; fin_cases j
    · exact comparisonGamma_le_vertexBound (μ 0)
    · exact comparisonGamma_le_vertexBound (μ 1)
    · exact comparisonGamma_le_vertexBound (μ 2)
    · exact comparisonGamma_le_vertexBound (μ 3)
    · exact comparisonOne_le_vertexBound
  calc
    _ ≤ ‖comparisonTrace‖*‖comparisonNumeratorWord
        ![euclideanGamma (μ 0),euclideanGamma (μ 1),euclideanGamma (μ 2),euclideanGamma (μ 3),1] R m q‖ := comparisonTrace.le_opNorm _
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (comparisonCanonicalWord_bound _ _ m hB hV hR q) (norm_nonneg _)).trans_eq (by ring)

theorem comparison_graph_moment_orders (j : Fin 4) :
    1+((![2,1,2,4] : Fin 4 → ℕ) j : ℝ)/2 = (![2,3/2,2,3] : Fin 4 → ℝ) j := by
  fin_cases j <;> norm_num

theorem comparison_graph_actual_moments {a : ℝ} (ha : 0 < a) (M : ℝ) (j : Fin 4) :
    inverseMoment (oqedHeatMeasure a M) ((![2,3/2,2,3] : Fin 4 → ℝ) j) < ∞ := by
  apply oqedHeatMeasure_inverseMoment_finite ha M
  fin_cases j <;> norm_num

end UV
