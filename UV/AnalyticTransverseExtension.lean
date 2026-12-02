import UV.EuclideanTransverseTensor
import UV.RealAnalyticComplexGerm
import UV.EvenDescent
import UV.JordanResidueAnalytic

/-! Analytic regularity of the transverse scalar, derived from real
analyticity of the tensor at zero.  The axis germ is complexified from its
actual coefficients, made even using O(4) covariance, descended through the
square map, and divided by its proved simple coordinate factor. -/

noncomputable section
open Set Metric Filter
open scoped Topology RealInnerProductSpace

namespace UV

theorem covariant_transverse_axis_even
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (t : ℝ) :
    P ((-t) • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) =
      P (t • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) := by
  have h := hP (LinearIsometryEquiv.neg ℝ) (t • euclideanAxis 0)
    (euclideanAxis 1) (euclideanAxis 1)
  change P (-(t • euclideanAxis 0)) (-euclideanAxis 1) (-euclideanAxis 1) = _ at h
  simpa only [map_neg, LinearMap.neg_apply,
    neg_neg, neg_smul] using h

theorem analytic_transverse_scalar_extension
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    (hAnalytic : ∀ x y, AnalyticAt ℝ (fun q => P q x y) 0) :
    ∃ (ρ : ℝ) (g : ℂ → ℂ), 0 < ρ ∧ AnalyticOnNhd ℂ g (ball 0 ρ) ∧
      (∀ q : MomentumFour, q ≠ 0 → ‖q‖ ^ 2 < ρ →
        transverseScalarCoefficient P (‖q‖ ^ 2) = g ((‖q‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ q : MomentumFour, ‖q‖ ^ 2 < ρ → ∀ x y,
        P q x y =
          (((‖q‖ ^ 2 * inner ℝ x y - inner ℝ q x * inner ℝ q y) : ℝ) : ℂ) *
            g ((‖q‖ ^ 2 : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun t => P (t • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1)
  have hzero : P 0 = 0 := continuous_ward_tensor_zero P hWard
    (fun x y => (hAnalytic x y).continuousAt)
  have hf0 : f 0 = 0 := by simp [f, hzero]
  have hf : AnalyticAt ℝ f 0 := by
    have hc : AnalyticAt ℝ (fun q => P q (euclideanAxis 1) (euclideanAxis 1))
        ((0 : ℝ) • euclideanAxis 0) := by
      simpa only [zero_smul] using hAnalytic (euclideanAxis 1) (euclideanAxis 1)
    have hs : AnalyticAt ℝ (fun t : ℝ => t • euclideanAxis 0) 0 :=
      analyticAt_id.smul analyticAt_const
    exact hc.comp (f := fun t : ℝ => t • euclideanAxis 0) hs
  have he : ∀ t, f (-t) = f t := covariant_transverse_axis_even P hP
  obtain ⟨R,F,hR,hF,hEven,hReal⟩ := real_analytic_even_complex_germ hf he
  let b := evenSquareDescent F
  let g := dslope b 0
  have hb : AnalyticOnNhd ℂ b (ball 0 (R ^ 2)) :=
    evenSquareDescent_analyticOnNhd hR hF hEven
  have hb0 : b 0 = 0 := by
    calc
      b 0 = F 0 := by simp [b, evenSquareDescent]
      _ = f 0 := by simpa only [Complex.ofReal_zero] using hReal 0 (by simpa using hR)
      _ = 0 := hf0
  have hg : AnalyticOnNhd ℂ g (ball 0 (R ^ 2)) :=
    analyticOnNhd_dslope hb (mem_ball_self (sq_pos_of_pos hR))
  have hscalar : ∀ q : MomentumFour, q ≠ 0 → ‖q‖ ^ 2 < R ^ 2 →
      transverseScalarCoefficient P (‖q‖ ^ 2) = g ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    intro q hq hqr
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hqR : ‖q‖ < R := by nlinarith [norm_nonneg q]
    have hnc : ((‖q‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn)
    have hbq : b ((‖q‖ ^ 2 : ℝ) : ℂ) = f ‖q‖ := by
      rw [Complex.ofReal_pow]
      exact (evenSquareDescent_sq hEven (‖q‖ : ℂ)).trans
        (hReal ‖q‖ (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hqR))
    dsimp only [g]
    rw [dslope_of_ne b hnc, slope, vsub_eq_sub, sub_zero, hb0, sub_zero,
      hbq, smul_eq_mul, transverseScalarCoefficient, Real.sqrt_sq (norm_nonneg q)]
    dsimp only [f]
    ring
  refine ⟨R ^ 2, g, sq_pos_of_pos hR, hg, hscalar, ?_⟩
  intro q hq x y
  by_cases hz : q = 0
  · subst q
    simp [hzero]
  · rw [orthogonally_covariant_transverse_tensor P hP hWard q hz,
      hscalar q hz hq]

end UV
