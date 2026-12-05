import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! Complex affine scores on the finite Euclidean normal block of a fixed
post-GTL sector-plane.  A positive semidefinite covariance is allowed,
as required when the boundary seam removes normal directions. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder

namespace UV.SewnGaussianScores

variable {n r d : ℕ}

/-- Coordinatewise inclusion of a real normal vector in its complexification. -/
abbrev ofR {s : ℕ} (x : Fin s → ℝ) : Fin s → ℂ :=
  Complex.ofRealHom ∘ x

/-- The finite normal law with mean `m` and covariance `cov`, constructed
as the affine image of independent standard normal coordinates. -/
def law (m : Fin n → ℝ) (cov : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
    (fun x => m + (CFC.sqrt cov) *ᵥ x)

private theorem product_transform (w : Fin r → ℂ) :
    Integrable (fun x : Fin r → ℝ => Complex.exp (w ⬝ᵥ ofR x))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    (∫ x : Fin r → ℝ, Complex.exp (w ⬝ᵥ ofR x)
      ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      Complex.exp ((w ⬝ᵥ w) / 2) := by
  have h1 (i : Fin r) : Integrable (fun x : ℝ => Complex.exp (w i * x)) (gaussianReal 0 1) :=
    integrable_cexp_mul_of_re_mem_integrableExpSet (X := id) aemeasurable_id
      (by rw [integrableExpSet_id_gaussianReal]; trivial)
  have h2 (i : Fin r) : (∫ x : ℝ, Complex.exp (w i * x) ∂gaussianReal 0 1) =
      Complex.exp ((w i * w i) / 2) := by
    simpa [complexMGF, pow_two] using
      (complexMGF_id_gaussianReal (μ := 0) (v := 1) (w i))
  simp only [dotProduct, ofR, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.exp_sum]
  refine ⟨Integrable.fintype_prod h1, ?_⟩
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Complex.exp (w i * x))]
  simp_rw [h2]
  rw [← Complex.exp_sum, Finset.sum_div]

private theorem complexified_mulVec (C : Matrix (Fin n) (Fin r) ℝ) (x : Fin r → ℝ) :
    ofR (C *ᵥ x) = C.map Complex.ofRealHom *ᵥ ofR x :=
  funext (Complex.ofRealHom.map_mulVec C x)

private theorem complexified_add (a b : Fin n → ℝ) : ofR (a + b) = ofR a + ofR b :=
  funext fun i => Complex.ofReal_add (a i) (b i)

/-- The integral is absolutely integrable, and the transpose in its exponent is bilinear. -/
theorem full_gaussian (m : Fin n → ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (hcov : cov.PosSemidef) (z : Fin n → ℂ) :
    Integrable (fun y => Complex.exp (z ⬝ᵥ ofR y)) (law m cov) ∧
    (∫ y, Complex.exp (z ⬝ᵥ ofR y) ∂law m cov) =
      Complex.exp (z ⬝ᵥ ofR m + (z ⬝ᵥ cov.map Complex.ofRealHom *ᵥ z) / 2) := by
  let C := CFC.sqrt cov
  let B := C.map Complex.ofRealHom
  have hs : Cᵀ = C := by
    have h : C.PosSemidef := (CFC.sqrt_nonneg cov).posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have hbb : B * Bᵀ = cov.map Complex.ofRealHom := by
    change C.map Complex.ofRealHom * Cᵀ.map Complex.ofRealHom = _
    rw [← Matrix.map_mul, hs, CFC.sqrt_mul_sqrt_self cov hcov.nonneg]
  have hq : (z ᵥ* B) ⬝ᵥ (z ᵥ* B) = z ⬝ᵥ cov.map Complex.ofRealHom *ᵥ z := by
    rw [← hbb, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  have he (x : Fin n → ℝ) : Complex.exp (z ⬝ᵥ ofR (m + C *ᵥ x)) =
      Complex.exp (z ⬝ᵥ ofR m) * Complex.exp ((z ᵥ* B) ⬝ᵥ ofR x) := by
    rw [complexified_add, dotProduct_add, complexified_mulVec, dotProduct_mulVec, Complex.exp_add]
  have hm : Measurable (fun x : Fin n → ℝ => m + C *ᵥ x) := by
    apply measurable_pi_lambda; intro i
    change Measurable (fun x : Fin n → ℝ => m i + ∑ j, C i j * x j)
    fun_prop
  have hz : Measurable (fun y : Fin n → ℝ => Complex.exp (z ⬝ᵥ ofR y)) := by
    change Measurable (fun y : Fin n → ℝ => Complex.exp (∑ i, z i * (y i : ℂ)))
    fun_prop
  have ht := product_transform (z ᵥ* B)
  unfold law
  constructor
  · apply (integrable_map_measure hz.aestronglyMeasurable hm.aemeasurable).2
    change Integrable (fun x => Complex.exp (z ⬝ᵥ ofR (m + C *ᵥ x))) _
    simp_rw [he]
    exact ht.1.const_mul _
  · rw [integral_map hm.aemeasurable hz.aestronglyMeasurable]
    simp_rw [he]
    rw [integral_const_mul, ht.2, hq, ← Complex.exp_add]


/-- The vector `u + i v` for real source and phase scores. -/
def score (u v : Fin n → ℝ) (i : Fin n) : ℂ := ⟨u i, v i⟩

private theorem real_exponent (m u v : Fin n → ℝ) (cov : Matrix (Fin n) (Fin n) ℝ) :
    ((score u v ⬝ᵥ ofR m) + (score u v ⬝ᵥ cov.map Complex.ofRealHom *ᵥ score u v) / 2).re =
      u ⬝ᵥ m + ((u ⬝ᵥ cov *ᵥ u) - (v ⬝ᵥ cov *ᵥ v)) / 2 := by
  have h (i : Fin n) : (cov.map Complex.ofRealHom *ᵥ score u v) i =
      score (cov *ᵥ u) (cov *ᵥ v) i := by
    apply Complex.ext <;> simp [mulVec, dotProduct, score, Complex.mul_re, Complex.mul_im]
  change ((score u v ⬝ᵥ ofR m) + (∑ i, score u v i *
    (cov.map Complex.ofRealHom *ᵥ score u v) i) / 2).re = _
  simp_rw [h]
  simp [dotProduct, score, ofR, Complex.mul_re, Complex.div_ofNat_re, Finset.sum_sub_distrib]

private theorem pullback (A : Matrix (Fin n) (Fin d) ℝ) (k : Fin d → ℝ) (w : Fin n → ℝ) :
    (A *ᵥ k) ⬝ᵥ w = (Aᵀ *ᵥ w) ⬝ᵥ k := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose]

private theorem affine_square (cov : Matrix (Fin n) (Fin n) ℝ) (hs : covᵀ = cov)
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (k : Fin d → ℝ) :
    (A *ᵥ k + b) ⬝ᵥ cov *ᵥ (A *ᵥ k + b) =
      k ⬝ᵥ (Aᵀ * cov * A) *ᵥ k + 2 * ((Aᵀ *ᵥ (cov *ᵥ b)) ⬝ᵥ k) + b ⬝ᵥ cov *ᵥ b := by
  have cross : b ⬝ᵥ cov *ᵥ (A *ᵥ k) = (A *ᵥ k) ⬝ᵥ cov *ᵥ b := by
    rw [dotProduct_comm, pullback, hs, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, ← mulVec_mulVec]
  rw [cross, pullback A k (cov *ᵥ b), pullback A k (cov *ᵥ (A *ᵥ k)),
    dotProduct_comm (Aᵀ *ᵥ (cov *ᵥ (A *ᵥ k))) k]
  ring

/-- The signed quadratic and linear coefficients of the modulus for arbitrary
routings, including singular or indefinite signed forms. -/
theorem signed_affine_modulus (m u₀ v₀ : Fin n → ℝ) (cov : Matrix (Fin n) (Fin n) ℝ)
    (hcov : cov.PosSemidef) (U V : Matrix (Fin n) (Fin d) ℝ) (k : Fin d → ℝ) :
    let Q := (1 / 2 : ℝ) • (Vᵀ * cov * V - Uᵀ * cov * U)
    let h := Uᵀ *ᵥ (m + cov *ᵥ u₀) - Vᵀ *ᵥ (cov *ᵥ v₀)
    let c := u₀ ⬝ᵥ m + ((u₀ ⬝ᵥ cov *ᵥ u₀) - (v₀ ⬝ᵥ cov *ᵥ v₀)) / 2
    let z := score (U *ᵥ k + u₀) (V *ᵥ k + v₀)
    ‖∫ y, Complex.exp (z ⬝ᵥ ofR y) ∂law m cov‖ = Real.exp (c + h ⬝ᵥ k - k ⬝ᵥ Q *ᵥ k) := by
  dsimp only
  rw [(full_gaussian _ _ hcov _).2, Complex.norm_exp, real_exponent]
  congr 1
  have hs : covᵀ = cov := by simpa only [conjTranspose_eq_transpose_of_trivial] using hcov.isHermitian.eq
  rw [affine_square cov hs U, affine_square cov hs V, add_dotProduct, pullback]
  simp only [mulVec_add, sub_dotProduct, add_dotProduct, smul_mulVec, sub_mulVec,
    dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

/-- Any Gaussian measure with the prescribed coordinate means and covariances
is the square-root pushforward used above, including for singular covariance. -/
theorem law_eq_of_gaussian_moments (μ : Measure (Fin n → ℝ)) [IsGaussian μ]
    (m : Fin n → ℝ) (cov : Matrix (Fin n) (Fin n) ℝ) (hcov : cov.PosSemidef)
    (hm : ∀ i, (∫ y, y i ∂μ) = m i)
    (hc : ∀ i j, covariance (fun y => y i) (fun y => y j) μ = cov i j) :
    μ = law m cov := by
  haveI : IsFiniteMeasure (law m cov) := by unfold law; infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  let a := fun i : Fin n => L.comp (.single ℝ (fun _ : Fin n => ℝ) i) 1
  have hL (y : Fin n → ℝ) : L y = a ⬝ᵥ y := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => ℝ) L y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (L.comp (.single ℝ (fun _ : Fin n => ℝ) i)).map_smul (y i) (1 : ℝ)
    simpa [a, smul_eq_mul, mul_comm] using h
  have hcoord (i : Fin n) : MemLp (fun y : Fin n → ℝ => y i) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) 2 (by simp)
  have ha (i : Fin n) : MemLp (fun y : Fin n → ℝ => a i * y i) 2 μ :=
    (hcoord i).const_mul _
  have hmean : (∫ y, L y ∂μ) = a ⬝ᵥ m := by
    simp_rw [hL]
    unfold dotProduct
    rw [integral_finset_sum _ fun i _ => (ha i).integrable (by norm_num)]
    simp_rw [integral_const_mul, hm]
  have hvar : variance L μ = a ⬝ᵥ cov *ᵥ a := by
    have hf : (⇑L) = (fun y => ∑ i, a i * y i) := funext hL
    rw [hf, variance_fun_sum ha]
    simp_rw [covariance_mul_left, covariance_mul_right, hc]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let z := Complex.I • ofR a
  have hd (x : Fin n → ℝ) : ofR a ⬝ᵥ ofR x = (a ⬝ᵥ x : ℝ) :=
    (Complex.ofRealHom.map_dotProduct a x).symm
  have hz (x : Fin n → ℝ) : z ⬝ᵥ ofR x = (a ⬝ᵥ x : ℝ) * Complex.I := by
    simp [z, hd, mul_comm]
  have hq : z ⬝ᵥ cov.map Complex.ofRealHom *ᵥ z = -((a ⬝ᵥ cov *ᵥ a : ℝ) : ℂ) := by
    simp only [z, mulVec_smul, ← complexified_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hd, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [IsGaussian.charFunDual_eq, integral_complex_ofReal, hmean, hvar, charFunDual_apply]
  simp_rw [hL, ← hz]
  rw [(full_gaussian m cov hcov z).2, hz, hq]
  congr 1
  ring

end UV.SewnGaussianScores
