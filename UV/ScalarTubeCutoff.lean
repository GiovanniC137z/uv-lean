import UV.ScalarTube
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A certified radial quadrature tail for the actual two-line bubble
throughout a common closed subtube of the Euclidean continuation. -/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped Topology
namespace UV

def bubbleTailPolynomial (b R : ℝ) :=
  R^3/b + 3*R^2/b^2 + 6*R/b^3 + 6/b^4

theorem bubble_cubic_exponential_tail {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    (∫ r in Ioi R, r^3*exp (-b*r)) = exp (-b*R)*bubbleTailPolynomial b R := by
  let F := fun r : ℝ => -(exp (-b*r)*bubbleTailPolynomial b r)
  have hd (r : ℝ) : HasDerivAt F (r^3*exp (-b*r)) r := by
    have hP := (((((hasDerivAt_id r).pow 3).div_const b).add
      ((((hasDerivAt_id r).pow 2).const_mul 3).div_const (b^2))).add
      (((hasDerivAt_id r).const_mul 6).div_const (b^3))).add_const (6/b^4)
    convert ((((hasDerivAt_id r).const_mul (-b)).exp.mul hP).neg) using 1
    dsimp
    field_simp
    ring
  have lim (n : ℕ) : Tendsto (fun r : ℝ => r^n*exp (-b*r)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) b hb
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hw := (((((lim 3).div_const b).add (((lim 2).const_mul 3).div_const (b^2))).add
      (((lim 1).const_mul 6).div_const (b^3))).add (((lim 0).const_mul 6).div_const (b^4))).neg
    simp only [zero_div,mul_zero,add_zero,neg_zero] at hw
    apply hw.congr
    intro r
    dsimp [F,bubbleTailPolynomial]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r (_ : r ∈ Ici R) => hd r)
    (fun r hr => mul_nonneg (pow_nonneg (hR.trans hr.le) 3) (exp_pos _).le) hlim
  simpa [F] using h

private theorem exponential_outside_ball {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    (2*π)^(-4:ℤ) * (∫ k : ScalarMomentum in (closedBall 0 R)ᶜ, exp (-b*‖k‖)) =
      (8*π^2)⁻¹ * (exp (-b*R)*bubbleTailPolynomial b R) := by
  have h := fourier_radial_integral ((Ioi R).indicator (fun r => exp (-b*r)))
  have lhs : (fun k : ScalarMomentum => (Ioi R).indicator (fun r => exp (-b*r)) ‖k‖) =
      (closedBall 0 R)ᶜ.indicator (fun k : ScalarMomentum => exp (-b*‖k‖)) := by
    funext k
    simp only [indicator,mem_Ioi,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
  have rhs : (fun r : ℝ => r^3*(Ioi R).indicator (fun t => exp (-b*t)) r) =
      (Ioi R).indicator (fun r => r^3*exp (-b*r)) := by
    funext r
    by_cases hr : R < r <;> simp [indicator,hr]
  rwa [lhs,integral_indicator measurableSet_closedBall.compl,rhs,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hR),
    bubble_cubic_exponential_tail hb hR] at h

def scalarTubeCutoff (a M m R : ℝ) (P : TubeMomentum) : ℂ :=
  (((2*π)^(-4:ℤ):ℝ):ℂ) * ∫ k in closedBall 0 R, scalarTubeIntegrand a M m P k

/-- Uniform in all real parts and all imaginary parts up to d<2 min(m,M);
R is a numerical cutoff within an already absolutely convergent integral. -/
theorem scalar_tube_cutoff_error {a M m d R : ℝ} (ha : 0<a) (hM : 0<M) (hm : 0<m)
    (hd : 0≤d) (hsub : d < 2*min m M) (hR : 0≤R)
    (P : TubeMomentum) (hP : ‖tubeImag P‖ ≤ d) :
    ‖scalarTubeBubble a M m P - scalarTubeCutoff a M m R P‖ ≤
      exp (2*a*M-2*a*R)/(8*π^2*(m^2-d^2/4)^2)*bubbleTailPolynomial (2*a) R := by
  let S := closedBall (0:ScalarMomentum) R
  let G := scalarTubeIntegrand a M m P
  let C := exp (2*a*M)/(m^2-d^2/4)^2
  have hG : Integrable G := scalarTubeIntegrand_integrable ha hm hM (hP.trans_lt hsub)
  have tail := norm_integral_le_integral_norm (μ:=volume.restrict Sᶜ) G
  have major := integral_mono (μ:=volume.restrict Sᶜ) hG.norm.integrableOn
    (scalarTubeEnvelope_integrable ha M m d).integrableOn (scalarTubeIntegrand_norm_bound ha hm hM hd hsub hP)
  have form : scalarTubeEnvelope a M m d = fun k => C*exp (-(2*a)*‖k‖) := by
    funext k; unfold scalarTubeEnvelope C; ring_nf
  rw [form,integral_const_mul] at major
  have diff : (∫ k, G k) - (∫ k in S, G k) = ∫ k in Sᶜ, G k := by
    rw [←integral_add_compl (s:=S) measurableSet_closedBall hG]; abel
  unfold scalarTubeBubble scalarTubeCutoff
  rw [←mul_sub,diff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (tail.trans major) (by positivity : 0 ≤ (2*π)^(-4:ℤ))).trans_eq
  rw [mul_left_comm,exponential_outside_ball (by positivity : 0<2*a) hR]
  rw [sub_eq_add_neg,Real.exp_add]
  dsimp [C]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end UV
