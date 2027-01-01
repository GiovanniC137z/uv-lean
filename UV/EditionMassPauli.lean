import UV.CliffordWard
import UV.DepthAsymptotics
import UV.RadialAveraging

/-! Fixed endpoint displacement in a constant magnetic field. -/
noncomputable section
namespace UV.EditionMass
open MeasureTheory Set Metric Real Filter
open scoped Topology Matrix

/-- Indices zero and one represent spatial axes 1 and 2 respectively. -/
def magnetic := (Complex.I / 2) •
  (euclideanGamma 0 * euclideanGamma 1 - euclideanGamma 1 * euclideanGamma 0)

def spinNumerator (m : ℝ) (p : DiracMomentum) : ℝ :=
  (Matrix.trace (freeDiracNumerator m p * magnetic * freeDiracNumerator m p * magnetic)).re / 2

set_option maxHeartbeats 2000000 in
theorem spin_value (m : ℝ) (p : DiracMomentum) :
    spinNumerator m p = 2*(m^2 + p 0^2 + p 1^2 - p 2^2 - p 3^2) := by
  simp [spinNumerator,magnetic,freeDiracNumerator,diracSlash,euclideanGamma,Matrix.trace,
    Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul,Matrix.one_apply]
  ring

def radialWeight (m : ℝ) (p : DiracMomentum) := ((m^2 + ‖p‖^2)^2)⁻¹

private theorem coord_eq (m R : ℝ) (i j : Fin 4) :
    (∫ p : DiracMomentum in ball 0 R, p i ^ 2 * radialWeight m p) =
    ∫ p : DiracMomentum in ball 0 R, p j ^ 2 * radialWeight m p := by
  let A := radialCoordinateSwap i j
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    ((ball (0:DiracMomentum) R).indicator (fun p => p i^2 * radialWeight m p))
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,← h]
  apply integral_congr_ae
  filter_upwards with p
  have hs : A p i = p j := by rw [show A p i = p (Equiv.swap i j i) from rfl,Equiv.swap_apply_left]
  simp only [indicator,mem_ball,dist_zero_right,A.norm_map,hs,radialWeight]

/-- Spin cancellation on every centered ball. Taking differences gives
the identity on every concentric finite shell. -/
theorem angular_trace {m : ℝ} (hm : 0 < m) (e L B R : ℝ) :
    (e*L*B)^2/(2*π)^4 * (∫ p in ball 0 R, spinNumerator m p * radialWeight m p) =
      2*(e*L*B)^2*m^2 * ((∫ p in ball 0 R, radialWeight m p)/(2*π)^4) := by
  have hc : Continuous (radialWeight m) := by
    unfold radialWeight
    fun_prop (disch := intro x; positivity)
  have hi : IntegrableOn (radialWeight m) (ball 0 R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hj (i : Fin 4) : IntegrableOn (fun p : DiracMomentum => p i^2 * radialWeight m p) (ball 0 R) :=
    ((by fun_prop : Continuous (fun p : DiracMomentum => p i^2 * radialWeight m p)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h1 := (hi.integrable.const_mul (m^2)).add (hj 0)
  have h2 := h1.add (hj 1)
  have h3 := h2.sub (hj 2)
  simp only [Pi.add_def, Pi.sub_def] at h1 h2 h3
  simp_rw [spin_value]
  simp only [mul_assoc (2:ℝ),sub_mul,add_mul]
  rw [integral_const_mul,integral_sub h3 (hj 3),integral_sub h2 (hj 2),
    integral_add h1 (hj 1),integral_add (hi.integrable.const_mul (m^2)) (hj 0),
    integral_const_mul,coord_eq m R 2 0,coord_eq m R 3 1]
  ring

/-- Exact radial primitive, including the coefficient of logarithmic growth. -/
theorem radial_log {m R : ℝ} (hm : 0<m) (hR : 0<R) :
    (∫ p in ball 0 R, radialWeight m p) =
      π^2 * (log ((m^2+R^2)/m^2) + m^2/(m^2+R^2) - 1) := by
  let f (r : ℝ) := ((m^2+r^2)^2)⁻¹
  let F (r : ℝ) := (log (m^2+r^2) + m^2/(m^2+r^2))/2
  have hd (r : ℝ) : HasDerivAt F (r^3 * f r) r := by
    have hD := ((hasDerivAt_id' r).pow 2).const_add (m^2)
    unfold F
    convert ((hD.log (by change m^2+r^2 ≠ 0; positivity)).add
      ((hasDerivAt_const r (m^2)).div hD (by change m^2+r^2 ≠ 0; positivity))).div_const 2 using 1
    dsimp [f]
    field_simp
    ring
  have hc : Continuous (fun r : ℝ => r^3 * f r) := by
    unfold f
    fun_prop (disch := intro x; positivity)
  have he : (ball (0:DiracMomentum) R).indicator (radialWeight m) =
      fun y => (Iio R).indicator f ‖y‖ := by
    ext y
    simp [indicator,mem_ball,f,radialWeight]
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume ((Iio R).indicator f),
    fourDimensional_unitBall_volume]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,Nat.reduceSub]
  have hp : (fun r : ℝ => r^3 * (Iio R).indicator f r) = (Iio R).indicator (fun r => r^3*f r) := by
    ext r; simp [indicator]
  rw [hp,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  unfold F
  rw [Real.log_div (by positivity) (by positivity),zero_pow (by decide : 2 ≠ 0),add_zero,
    div_self (by positivity)]
  push_cast
  ring
end UV.EditionMass
