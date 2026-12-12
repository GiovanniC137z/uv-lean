import UV.ShellRotationAngle
noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Set Metric Real Filter
open scoped Topology
variable {n : ℕ} {φ : ℝ → ℝ}

def angular (n : ℕ) (φ : ℝ → ℝ) (θ : ℝ) := ∫ y in disk n, weight φ θ y

theorem angular_cont (n : ℕ) (hp : Continuous φ) : Continuous (angular n φ) :=
  continuous_parametric_integral_of_continuous (f:=weight φ)
    (by unfold Function.uncurry weight radius; fun_prop) (isCompact_closedBall _ _)

def full (n : ℕ) (φ : ℝ → ℝ) (z : ℝ) :=
  (∫ x in disk (n+1), probe φ z x) / volume.real (disk (n+1))

theorem full_arc (n : ℕ) (hp : Continuous φ) :
    full n φ = fun z => response (angular n φ) z * (2/volume.real (disk (n+1))) := by
  funext z
  have h1 : z-π/2 ≤ z+π/2 := by linarith [Real.pi_pos]
  have hi : Integrable (Function.uncurry (fun y θ => cos (θ-z)*weight φ θ y))
      ((volume.restrict (disk n)).prod (volume.restrict (Icc (z-π/2) (z+π/2)))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)
      (by unfold Function.uncurry weight radius; fun_prop)
  unfold full response
  rw [slices (by unfold probe radius; fun_prop : Continuous (probe (n:=n) φ z))]
  have h : (∫ y in disk n, ∫ u in -(radius y)..radius y, probe φ z ((split n).symm (u,y))) =
      ∫ y in disk n, ∫ θ in Icc (z-π/2) (z+π/2), cos (θ-z)*weight φ θ y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (disk n) from measurableSet_closedBall)]
      with y hy
    rw [slice_angle hp z hy,intervalIntegral.integral_of_le h1,integral_Icc_eq_integral_Ioc]
  rw [h,integral_integral_swap hi,intervalIntegral.integral_of_le h1,← integral_Icc_eq_integral_Ioc]
  unfold angular
  simp_rw [integral_const_mul]
  ring

theorem volume_slice (n : ℕ) :
    volume.real (disk (n+1)) = 2 * ∫ y in disk n, radius y := by
  have h := slices (continuous_const (y:=(1:ℝ)) (X:=BallSpace n))
  simp only [setIntegral_const,smul_eq_mul,mul_one,intervalIntegral.integral_const] at h
  rw [h,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem full_contact (n : ℕ) (hp : Continuous φ) :
    deriv (deriv (full n φ)) 0 = φ 0 - full n φ 0 := by
  have he (θ : ℝ) (ht : cos θ = 0) :
      angular n φ θ = (∫ y in disk n, radius y) * φ 0 := by
    simp only [angular,weight,ht,mul_zero,integral_mul_const]
  have h := contact (angular_cont n hp)
  rw [he _ cos_pi_div_two,he _ (by rw [cos_neg,cos_pi_div_two]),add_self_div_two] at h
  have hv : volume.real (disk (n+1)) ≠ 0 := by
    rw [measureReal_def,disk,Measure.addHaar_closedBall volume _ zero_le_one,one_pow,ENNReal.ofReal_one,one_mul]
    exact (ENNReal.toReal_pos (measure_ball_pos volume (0:Rest (n+1)) zero_lt_one).ne' measure_ball_ne_top).ne'
  rw [full_arc n hp]
  rw [deriv_mul_const_field',deriv_mul_const_field]
  rw [h]
  field_simp
  linear_combination -(φ 0)*(volume_slice n)

end UV.ShellTailTest
