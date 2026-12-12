import UV.LockedMomentThreshold
import UV.AnalyticScalar
import UV.ExponentialTail
import UV.HeatMeasure

/-! For the O-QED comparison integral the derivative envelope can be
taken uniform up to infinite depth. The depth law varies with aM while
the unit carrier and the sector label stay fixed. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (diamond : Plane E)

theorem Plane.oqed_scaling {a : ℝ} (ha : 0 ≤ a) (M : ℝ) (q : LoopMomentum) :
    laplace (oqedHeatMeasure a M) (diamond.lineSquare q) =
      laplace (oqedMeasure (a*M)) (a^2 * diamond.lineSquare q) ∧
    laplace (oqedMeasure (a*M)) (a^2 * diamond.lineSquare q) =
      kernel a M (‖q‖^2) := by
  rw [Plane.lineSquare_norm, oqedHeatMeasure_laplace ha (sq_nonneg _) M]
  refine ⟨?_,?_⟩
  all_goals
    rw [oqedLaplace_nonnegative _ _ (by positivity),
      show (a*M)^2 + a^2*‖q‖^2 = a^2 * (‖q‖^2 + M^2) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq ha]
    unfold kernel depthProfile
    congr 1
    ring

theorem Plane.oqed_line {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (M m : ℝ) :
    diamond.momentDensity (oqedMeasure (a*M)) a m d = oneLineIntegrand d a M m ∧
    Integrable (diamond.momentDensity (oqedMeasure (a*M)) a m d) ∧
    (2*π)^(-4:ℤ) * (∫ q, diamond.momentDensity (oqedMeasure (a*M)) a m d q) =
      oneLineComparison d a M m := by
  have he : diamond.momentDensity (oqedMeasure (a*M)) a m d = oneLineIntegrand d a M m := by
    funext q
    rw [Plane.momentDensity, (diamond.oqed_scaling ha.le M q).2, diamond.lineSquare_norm]
    rfl
  rw [he]
  exact ⟨rfl,oneLineIntegrand_integrable hd ha M m,rfl⟩

def Plane.depthSample (d a M m : ℝ) (n : ℕ) (q : LoopMomentum) :=
  ‖q‖^d * |iteratedDeriv n (fun b => kernel b M (diamond.lineSquare q)) a| /
    (diamond.lineSquare q + m^2)

theorem Plane.depthSample_bound {a b M K : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hM : 0 ≤ M) (hK : M ≤ K) (m : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (q : LoopMomentum) :
    diamond.depthSample d a M m n q ≤
      exp (b*K) * oneLineIntegrand (d+n) b 0 m q := by
  have h : |iteratedDeriv n (fun t => kernel t M (‖q‖^2)) a| ≤
      exp (b*K) * ‖q‖^n * exp (-(b*‖q‖)) := by
    have h₀ := kernel_depth_derivative_bound hb le_rfl le_rfl hM hK (sq_nonneg ‖q‖) n
    rw [sqrt_sq (norm_nonneg _)] at h₀
    refine le_trans ?_ h₀
    simp only [kernel_iteratedDeriv_depth, abs_mul, abs_of_pos (kernel_pos _ _ _)]
    exact mul_le_mul_of_nonneg_left (kernel_antitone_depth ha hM (sq_nonneg _)) (abs_nonneg _)
  rw [Plane.depthSample, diamond.lineSquare_norm]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg _) d)) (by positivity)) ?_
  simp only [oneLineIntegrand, kernel, depthProfile, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sqrt_sq (norm_nonneg _), sub_zero, neg_mul]
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) hd (by positivity), Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem Plane.depthSample_tail {d a b M K R : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (ha : b ≤ a)
    (hM : 0 ≤ M) (hK : M ≤ K) (hR : 0 < R) (m : ℝ) (n : ℕ) :
    Integrable (diamond.depthSample d a M m n) ∧
    (2*π)^(-4:ℤ) * (∫ q in {q : LoopMomentum | R < ‖q‖}, diamond.depthSample d a M m n q) ≤
      exp (b*K) * (1 / (8*π^2*b^(d+n+2)) * upperIncompleteGamma (d+n+2) (b*R)) := by
  have hg := (oneLineIntegrand_integrable (d := d+n) (by positivity) hb 0 m).const_mul (exp (b*K))
  have h := diamond.depthSample_bound hb ha hM hK m hd n
  have hi : Integrable (diamond.depthSample d a M m n) := by
    refine hg.mono' ?_ (Eventually.of_forall fun q => ?_)
    · unfold Plane.depthSample
      simp_rw [Plane.lineSquare_norm, kernel_iteratedDeriv_depth]
      unfold kernel depthProfile
      apply Measurable.aestronglyMeasurable
      fun_prop
    · refine le_trans (Real.norm_of_nonneg ?_).le (h q)
      unfold Plane.depthSample
      rw [Plane.lineSquare_norm]
      positivity
  refine ⟨hi,?_⟩
  have ht := oqed_exponential_line_tail (d := d+n) (M := 0) (m := m) (by positivity) hb hR
  rw [mul_zero, exp_zero] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono hi.integrableOn hg.integrableOn h)
    (by positivity)) ?_
  rw [integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (exp_pos _).le

end UV.SectorPlane
