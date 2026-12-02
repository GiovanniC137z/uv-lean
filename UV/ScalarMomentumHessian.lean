import UV.ScalarDerivativeCoefficients
import UV.WardLinearCoefficient

/-! The actual momentum Hessian of the scalar bubble and its full tensor
gradient-product identity. Both derivatives are genuine Frechet derivatives.
The gradient-product integral is proved absolutely integrable before its
rotational average is evaluated; no differentiated-integral identity is assumed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology BigOperators RealInnerProductSpace

namespace UV

theorem scalarBubble_hasFDerivAt {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (P : ScalarMomentum) :
    HasFDerivAt (scalarBubble a M m)
      ((-positiveRealMoment (oqedScalarLaplaceMeasure a M m) 1 (‖P‖ ^ 2)) •
        (2 • innerSL ℝ P)) P := by
  have hR : 0 < 4 * (min m M) ^ 2 := by have hmin := lt_min hm hM; positivity
  have hd := positive_real_moment_hasDerivAt hR
    (oqedScalarLaplaceMeasure_positive (M := M) ha m)
    (fun s hs hsR => oqedScalarLaplaceMeasure_exponential_integrable ha hM hm hs hsR)
    0 (w := ‖P‖ ^ 2) (by nlinarith [sq_nonneg ‖P‖])
  have hd' : HasDerivAt (positiveRealLaplace (oqedScalarLaplaceMeasure a M m))
      (-positiveRealMoment (oqedScalarLaplaceMeasure a M m) 1 (‖P‖ ^ 2))
      (‖P‖ ^ 2) := by
    have he : positiveRealMoment (oqedScalarLaplaceMeasure a M m) 0 =
        positiveRealLaplace (oqedScalarLaplaceMeasure a M m) := by
      funext u
      simp only [positiveRealMoment, positiveRealLaplace, pow_zero, one_mul]
    simpa only [he, zero_add] using hd
  have hc := hd'.comp_hasFDerivAt P (hasStrictFDerivAt_norm_sq P).hasFDerivAt
  convert hc using 1
  funext Q
  exact scalarBubble_positive_laplace ha hm Q

theorem scalarBubble_fderiv {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (P : ScalarMomentum) :
    fderiv ℝ (scalarBubble a M m) P =
      (-positiveRealMoment (oqedScalarLaplaceMeasure a M m) 1 (‖P‖ ^ 2)) •
        (2 • innerSL ℝ P) :=
  (scalarBubble_hasFDerivAt ha hM hm P).fderiv

/-- The complete second Frechet derivative at the origin, including all
mixed directions, is the scalar first invariant coefficient times 2 times
the Euclidean inner product. -/
theorem scalarBubble_fderiv_hasFDerivAt_zero {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) :
    HasFDerivAt (fderiv ℝ (scalarBubble a M m))
      ((2 * scalarLaplaceCoefficient a M m 1) •
        (innerSL ℝ : ScalarMomentum →L[ℝ] ScalarMomentum →L[ℝ] ℝ)) 0 := by
  have hR : 0 < 4 * (min m M) ^ 2 := by have hmin := lt_min hm hM; positivity
  have hd := (positive_real_moment_hasDerivAt hR
    (oqedScalarLaplaceMeasure_positive (M := M) ha m)
    (fun s hs hsR => oqedScalarLaplaceMeasure_exponential_integrable ha hM hm hs hsR)
    1 (w := 0) (by linarith)).neg
  have hn := (hasStrictFDerivAt_norm_sq (0 : ScalarMomentum)).hasFDerivAt
  have hg : HasFDerivAt (fun P : ScalarMomentum =>
      -positiveRealMoment (oqedScalarLaplaceMeasure a M m) 1 (‖P‖ ^ 2))
      (0 : ScalarMomentum →L[ℝ] ℝ) 0 := by
    have hc := hd.comp_hasFDerivAt_of_eq 0 hn (by simp)
    simpa using hc
  have hl : HasFDerivAt (fun P : ScalarMomentum => 2 • innerSL ℝ P)
      (2 • (innerSL ℝ : ScalarMomentum →L[ℝ] ScalarMomentum →L[ℝ] ℝ)) 0 :=
    (innerSL ℝ : ScalarMomentum →L[ℝ] ScalarMomentum →L[ℝ] ℝ).hasFDerivAt.const_smul 2
  have h := hg.fun_smul hl
  convert h using 1
  · funext P
    exact scalarBubble_fderiv ha hM hm P
  · ext v w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_apply,
      innerSL_apply, smul_eq_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      inner_zero_left]
    simp only [scalarLaplaceCoefficient, positiveLaplaceCoeff, pow_one,
      neg_one_mul, Nat.factorial_one, Nat.cast_one, div_one]
    ring

theorem scalarBubble_momentum_hessian_zero {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (v w : ScalarMomentum) :
    fderiv ℝ (fderiv ℝ (scalarBubble a M m)) 0 v w =
      2 * scalarLaplaceCoefficient a M m 1 * ⟪v, w⟫ := by
  rw [(scalarBubble_fderiv_hasFDerivAt_zero ha hM hm).fderiv]
  rfl

theorem scalarCovariance_hasFDerivAt {a M m : ℝ}
    (hM : 0 < M) (hm : 0 < m) (k : ScalarMomentum) :
    HasFDerivAt (scalarCovariance a M m)
      (deriv (scalarRadialLine a M m) (‖k‖ ^ 2) • (2 • innerSL ℝ k)) k := by
  have hd := (scalarRadialLine_hasDerivAt a M m
    (show ‖k‖ ^ 2 + M ^ 2 ≠ 0 by positivity)
    (show ‖k‖ ^ 2 + m ^ 2 ≠ 0 by positivity)).differentiableAt.hasDerivAt
  exact hd.comp_hasFDerivAt k (hasStrictFDerivAt_norm_sq k).hasFDerivAt

theorem scalarCovariance_directional_derivative {a M m : ℝ}
    (hM : 0 < M) (hm : 0 < m) (k v : ScalarMomentum) :
    fderiv ℝ (scalarCovariance a M m) k v =
      2 * ⟪k, v⟫ * deriv (scalarRadialLine a M m) (‖k‖ ^ 2) := by
  rw [(scalarCovariance_hasFDerivAt hM hm k).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
  ring

theorem scalarCovariance_coordinate_derivative {a M m : ℝ}
    (hM : 0 < M) (hm : 0 < m) (k : ScalarMomentum) (i : Fin 4) :
    fderiv ℝ (scalarCovariance a M m) k (EuclideanSpace.single i 1) =
      2 * k i * deriv (scalarRadialLine a M m) (‖k‖ ^ 2) := by
  rw [scalarCovariance_directional_derivative hM hm]
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]

theorem radial_inner_product_average {g : ℝ → ℝ} (hg : Measurable g)
    (hw : Integrable (fun k : ScalarMomentum => ‖k‖ ^ 2 * g (‖k‖ ^ 2)))
    (v w : ScalarMomentum) :
    Integrable (fun k : ScalarMomentum => ⟪k, v⟫ * ⟪k, w⟫ * g (‖k‖ ^ 2)) ∧
      (∫ k : ScalarMomentum, ⟪k, v⟫ * ⟪k, w⟫ * g (‖k‖ ^ 2)) =
        (⟪v, w⟫ / 4) * ∫ k : ScalarMomentum, ‖k‖ ^ 2 * g (‖k‖ ^ 2) := by
  have he : (fun k : ScalarMomentum => ⟪k, v⟫ * ⟪k, w⟫ * g (‖k‖ ^ 2)) =
      fun k => ∑ i : Fin 4, w i * (⟪k, v⟫ * k i * g (‖k‖ ^ 2)) := by
    funext k
    rw [PiLp.inner_apply k w]
    simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin 4) := radial_inner_coordinate_average hg hw v i
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => (hi i).1.const_mul (w i)), ?_⟩
  rw [integral_finset_sum _ (fun i _ => (hi i).1.const_mul (w i))]
  simp only [integral_const_mul]
  simp_rw [(hi _).2]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scalarCovariance_gradient_product_integrable {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (v w : ScalarMomentum) :
    Integrable (fun k => fderiv ℝ (scalarCovariance a M m) k v *
      fderiv ℝ (scalarCovariance a M m) k w) := by
  have hg : Measurable (fun u => deriv (scalarRadialLine a M m) u ^ 2) := by fun_prop
  have hw := radial_second_weight_integrable_of_scalar
    (scalarRadialLine_first_square_integrable ha hM hm)
  apply ((radial_inner_product_average hg hw v w).1.const_mul 4).congr
  filter_upwards with k
  rw [scalarCovariance_directional_derivative hM hm,
    scalarCovariance_directional_derivative hM hm]
  ring

/-- The true Fourier-normalized gradient tensor equals minus the true
momentum Hessian coefficient. Integrability is a separate proved theorem. -/
theorem scalarCovariance_gradient_product_integral {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (v w : ScalarMomentum) :
    (2 * π) ^ (-4 : ℤ) *
      (∫ k, fderiv ℝ (scalarCovariance a M m) k v *
        fderiv ℝ (scalarCovariance a M m) k w) =
      -(2 * scalarLaplaceCoefficient a M m 1 * ⟪v, w⟫) := by
  have hg : Measurable (fun u => deriv (scalarRadialLine a M m) u ^ 2) := by fun_prop
  have hw := radial_second_weight_integrable_of_scalar
    (scalarRadialLine_first_square_integrable ha hM hm)
  have he : (fun k => fderiv ℝ (scalarCovariance a M m) k v *
      fderiv ℝ (scalarCovariance a M m) k w) =
      fun k => 4 * (⟪k, v⟫ * ⟪k, w⟫ * deriv (scalarRadialLine a M m) (‖k‖ ^ 2) ^ 2) := by
    funext k
    rw [scalarCovariance_directional_derivative hM hm,
      scalarCovariance_directional_derivative hM hm]
    ring
  rw [he, integral_const_mul, (radial_inner_product_average hg hw v w).2]
  calc
    _ = ⟪v, w⟫ * ((2 * π) ^ (-4 : ℤ) *
        ∫ k : ScalarMomentum, ‖k‖ ^ 2 * deriv (scalarRadialLine a M m) (‖k‖ ^ 2) ^ 2) := by ring
    _ = _ := by
      rw [radial_second_weight_fourier (fun u => deriv (scalarRadialLine a M m) u ^ 2),
        scalarLaplace_first_coefficient_radial ha hM hm]
      ring

/-- Literal source Hessian/integration-by-parts identity, in every pair
of momentum directions and for the actual original scalar bubble. -/
theorem scalarBubble_hessian_gradient_identity {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (v w : ScalarMomentum) :
    fderiv ℝ (fderiv ℝ (scalarBubble a M m)) 0 v w =
      -((2 * π) ^ (-4 : ℤ) *
        ∫ k, fderiv ℝ (scalarCovariance a M m) k v *
          fderiv ℝ (scalarCovariance a M m) k w) := by
  rw [scalarBubble_momentum_hessian_zero ha hM hm,
    scalarCovariance_gradient_product_integral ha hM hm, neg_neg]

theorem scalarBubble_hessian_coordinate_identity {a M m : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (i j : Fin 4) :
    fderiv ℝ (fderiv ℝ (scalarBubble a M m)) 0
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -((2 * π) ^ (-4 : ℤ) *
        ∫ k, fderiv ℝ (scalarCovariance a M m) k (EuclideanSpace.single i 1) *
          fderiv ℝ (scalarCovariance a M m) k (EuclideanSpace.single j 1)) ∧
    fderiv ℝ (fderiv ℝ (scalarBubble a M m)) 0
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * (if i = j then 1 else 0) * scalarLaplaceCoefficient a M m 1 := by
  refine ⟨scalarBubble_hessian_gradient_identity ha hM hm _ _, ?_⟩
  rw [scalarBubble_momentum_hessian_zero ha hM hm]
  simp only [EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, EuclideanSpace.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

end UV
