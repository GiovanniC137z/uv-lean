import UV.RawDiracSpin
import UV.CompletionRootMagneticSourceIdentification

/-! Squaring the four-dimensional covariant Dirac differential on Schwartz
spinors in the Landau gauge. The two pairs of opposite spin shifts follow
from the actual derivative commutator and the four Euclidean gamma matrices. -/
noncomputable section
namespace UV.RawDirac
open UV.RootMagneticFreeGraph UV.RootMagneticCovariantSchwartz
open scoped SchwartzMap Matrix InnerProductSpace ComplexConjugate

abbrev Test := 𝓢(FourSpace, ℂ)
abbrev Spinor := Fin 4 → Test

def spacetimeDerivative (b : ℝ) (i : Fin 4) := covariantDerivative b 0 i.castSucc

def slash (b : ℝ) (f : Spinor) (k : Fin 4) : Test :=
  ∑ i, ∑ j, euclideanGamma i k j • spacetimeDerivative b i (f j)

/-- The spinor L² pairing of Schwartz test functions. -/
def pairing (f g : Spinor) : ℂ :=
  ∑ k, ⟪testEmbedding (f k), testEmbedding (g k)⟫_ℂ

theorem slash_skew (b : ℝ) (f g : Spinor) :
    pairing (slash b f) g = -pairing f (slash b g) := by
  have hh (i k l : Fin 4) : conj (euclideanGamma i k l) = euclideanGamma i l k :=
    congrFun (congrFun (euclideanGamma_isHermitian i).eq l) k
  have hd (i : Fin 4) (u v : Test) :
      ⟪testEmbedding (spacetimeDerivative b i u), testEmbedding v⟫_ℂ =
      -⟪testEmbedding u, testEmbedding (spacetimeDerivative b i v)⟫_ℂ :=
    covariantDerivative_skew b 0 i.castSucc u v
  simp only [pairing, slash, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hh, hd, mul_neg, Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  conv_lhs =>
    enter [2,k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,l]
    rw [Finset.sum_comm]

/-- The two tested first-order differentials appearing in D†D. -/
def dirac (b m : ℝ) (f : Spinor) (k : Fin 4) := (m : ℂ) • f k + slash b f k

def diracAdjoint (b m : ℝ) (f : Spinor) (k : Fin 4) := (m : ℂ) • f k - slash b f k

theorem dirac_adjoint_pairing (b m : ℝ) (f g : Spinor) :
    pairing (dirac b m f) g = pairing f (diracAdjoint b m g) := by
  have h := slash_skew b f g
  unfold pairing at *
  simp only [dirac, diracAdjoint, map_add, map_sub, map_smul, inner_add_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [h]; abel

private def term (b : ℝ) (k l i j : Fin 4) (f : Test) : Test :=
  (euclideanGamma i * euclideanGamma j) k l • spacetimeDerivative b i (spacetimeDerivative b j f)

private theorem diagonal_term (b : ℝ) (k l i : Fin 4) (f : Test) :
    term b k l i i f = (1 : DiracMatrix) k l • spacetimeDerivative b i (spacetimeDerivative b i f) := by
  unfold term
  have h := congrArg (fun M : DiracMatrix => M k l) (euclideanGamma_clifford i i)
  simp only [if_true, Matrix.add_apply, two_smul] at h
  have he : (euclideanGamma i * euclideanGamma i) k l = (1 : DiracMatrix) k l := by
    linear_combination (1/2 : ℂ) * h
  rw [he]

private theorem paired_term (b : ℝ) (k l : Fin 4) {i j : Fin 4} (hij : i ≠ j) (f : Test) :
    term b k l i j f + term b k l j i f =
      ((euclideanGamma i * euclideanGamma j) k l *
        (Complex.I * (curvatureCoefficient b i.castSucc j.castSucc : ℂ))) • f := by
  have h := congrArg (fun M : DiracMatrix => M k l) (euclideanGamma_clifford i j)
  simp only [if_neg hij, Matrix.add_apply, Matrix.zero_apply] at h
  have hswap : (euclideanGamma j * euclideanGamma i) k l =
      - (euclideanGamma i * euclideanGamma j) k l := by linear_combination h
  rw [term, term, hswap, neg_smul, ← sub_eq_add_neg, ← smul_sub, spacetimeDerivative, spacetimeDerivative,
    covariantDerivative_commutator, smul_smul]

private theorem square_entry (b : ℝ) (k l : Fin 4) (f : Test) :
    (∑ i, ∑ j, term b k l i j f) =
      (1 : DiracMatrix) k l • (∑ i, spacetimeDerivative b i (spacetimeDerivative b i f)) -
      (Matrix.diagonal (fun a => (shift b a : ℂ)) k l) • f := by
  let T (i j : Fin 4) := term b k l i j f
  change (∑ i, ∑ j, T i j) = _
  calc
    _ = (∑ i, T i i) + (T 0 1 + T 1 0) + (T 0 2 + T 2 0) + (T 0 3 + T 3 0) +
        (T 1 2 + T 2 1) + (T 1 3 + T 3 1) + (T 2 3 + T 3 2) := by
          simp only [Fin.sum_univ_four]; abel
    _ = _ := by
      dsimp only [T]
      simp only [diagonal_term, paired_term b k l (by decide : (0:Fin 4) ≠ 1),
        paired_term b k l (by decide : (0:Fin 4) ≠ 2), paired_term b k l (by decide : (0:Fin 4) ≠ 3),
        paired_term b k l (by decide : (1:Fin 4) ≠ 2), paired_term b k l (by decide : (1:Fin 4) ≠ 3),
        paired_term b k l (by decide : (2:Fin 4) ≠ 3), ← Finset.smul_sum]
      rw [← curvature_spin]
      have c01 : curvatureCoefficient b (0 : Fin 4).castSucc (1 : Fin 4).castSucc = b := rfl
      have c02 : curvatureCoefficient b (0 : Fin 4).castSucc (2 : Fin 4).castSucc = 0 := rfl
      have c03 : curvatureCoefficient b (0 : Fin 4).castSucc (3 : Fin 4).castSucc = 0 := rfl
      have c12 : curvatureCoefficient b (1 : Fin 4).castSucc (2 : Fin 4).castSucc = 0 := rfl
      have c13 : curvatureCoefficient b (1 : Fin 4).castSucc (3 : Fin 4).castSucc = 0 := rfl
      have c23 : curvatureCoefficient b (2 : Fin 4).castSucc (3 : Fin 4).castSucc = 0 := rfl
      simp only [c01, c02, c03, c12, c13, c23, Complex.ofReal_zero, mul_zero,
        zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul]
      module

/-- The exact componentwise square. All off-plane mixed derivatives cancel. -/
theorem slash_square (b : ℝ) (f : Spinor) (k : Fin 4) :
    slash b (slash b f) k =
      (∑ i, spacetimeDerivative b i (spacetimeDerivative b i (f k))) - (shift b k : ℂ) • f k := by
  have expand : slash b (slash b f) k = ∑ l, ∑ i, ∑ j, term b k l i j (f l) := by
    simp only [slash, map_sum, map_smul, Finset.smul_sum, smul_smul, term,
      Matrix.mul_apply, Finset.sum_smul]
    conv_lhs =>
      enter [2, i, 2, a]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, l, 2, i]
      rw [Finset.sum_comm]
  rw [expand]
  simp_rw [square_entry, Finset.sum_sub_distrib]
  simp [Matrix.one_apply, Matrix.diagonal_apply]

private theorem spatial_entries {α : Type*} (a b c d x y : α) (i : Fin 4) :
    ![a,b,c,d,x] i.castSucc = ![a,b,c,d,y] i.castSucc := by
  fin_cases i <;> rfl

private theorem spatial_mass_independent (b m : ℝ) (i : Fin 4) :
    covariantDerivative b m i.castSucc = spacetimeDerivative b i :=
  spatial_entries _ _ _ _ _ _ i

private theorem mass_direction (b m : ℝ) (f : Test) :
    covariantDerivative b m (Fin.last 4) (covariantDerivative b m (Fin.last 4) f) =
      -(m^2 : ℂ) • f := by
  have hlast : covariantDerivative b m (Fin.last 4) =
      (Complex.I * (m : ℂ)) • ContinuousLinearMap.id ℂ Test := rfl
  rw [hlast]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  have hsq : Complex.I * (m : ℂ) * (Complex.I * m) = -(m^2) := by
    calc _ = Complex.I^2 * (m : ℂ)^2 := by ring
         _ = _ := by rw [Complex.I_sq]; ring
  rw [hsq]

private theorem scalar_decomposition (b m : ℝ) (f : Test) :
    magneticTestScalar b m f =
      (m^2 : ℂ) • f - ∑ i, spacetimeDerivative b i (spacetimeDerivative b i f) := by
  rw [magneticTestScalar, Fin.sum_univ_castSucc, mass_direction]
  have hsum : (∑ i : Fin 4, covariantDerivative b m i.castSucc
      (covariantDerivative b m i.castSucc f)) = ∑ i, spacetimeDerivative b i (spacetimeDerivative b i f) :=
    Finset.sum_congr rfl fun i _ => by rw [spatial_mass_independent b m i]
  rw [hsum, neg_smul]
  abel

/-- The massive squared operator has a scalar magnetic part plus one of
the two real shifts on each spin component. -/
theorem massive_square (b m : ℝ) (f : Spinor) (k : Fin 4) :
    (m^2 : ℂ) • f k - slash b (slash b f) k =
      magneticTestScalar b m (f k) + (shift b k : ℂ) • f k := by
  rw [slash_square, scalar_decomposition]
  abel

theorem adjoint_square (b m : ℝ) (f : Spinor) (k : Fin 4) :
    diracAdjoint b m (dirac b m f) k =
      magneticTestScalar b m (f k) + (shift b k : ℂ) • f k := by
  have hlin (u v : Spinor) :
      slash b (fun i => (m : ℂ) • u i + v i) k = (m : ℂ) • slash b u k + slash b v k := by
    simp only [slash, map_add, map_smul, smul_add, smul_smul, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  rw [← massive_square, diracAdjoint, show dirac b m f =
    fun i => (m : ℂ) • f i + slash b f i from rfl, hlin]
  simp only [smul_add, smul_smul, sq]
  abel


end UV.RawDirac
