import UV.WardQuadraticCertificate
import UV.WardDerivativeIntegration
import UV.ScalarRadialDerivatives
import UV.KernelPowerIntegral
import UV.DepthAsymptotics

/-! Exact reduction of the source Ward benchmark (a=m=e=1) to a quadratic
Stieltjes integral. The cusp endpoint M=0 is included. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV

theorem oqed_unit_kappa_derivative_radial {M : ℝ} (hM : 0 ≤ M) :
    qedKappa (kernel 1 M) 1 1 = (8 * Real.pi ^ 2)⁻¹ *
      ∫ u in Ioi 0, u ^ 2 * kernel 1 M u ^ 2 / ((u + 1) * sqrt (u + M ^ 2)) := by
  let ρ := oqedHeatMeasure 1 M
  let F := wardLaplaceKernel ρ 1
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by
    filter_upwards [ae_positive_of_support_no_atom ρ
      (oqedHeatMeasure_no_negative (by norm_num) M) (oqedHeatMeasure_no_atom_zero (by norm_num) M)] with τ hτ
    exact hτ.le
  have hF (u : ℝ) (hu : 0 ≤ u) : F u = kernel 1 M u := by
    dsimp only [F]
    rw [wardLaplaceKernel_eq ρ 1 hu]
    norm_num only [one_pow, one_mul]
    exact oqedHeatMeasure_laplace (by norm_num) hu M
  have hi : IntegrableOn (fun u => F u ^ 2) (Ioi 0) := by
    apply (oqed_kernel_square_integrable (by norm_num : (0 : ℝ) < 1) hM).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hF u hu.le]
  have heq : qedKappa (kernel 1 M) 1 1 = qedKappa F 1 1 := by
    unfold qedKappa
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [hF u hu.le]
  rw [heq, qedKappa_laplace_derivative_formula ρ hp (by norm_num : (0 : ℝ) < 1) 1 1 hi]
  have hd (u : ℝ) (hu : 0 < u) : deriv F u = -1 / (2 * sqrt (u + M ^ 2)) * kernel 1 M u := by
    have he : F =ᶠ[𝓝 u] kernel 1 M := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      exact hF v hv.le
    rw [he.deriv_eq, (kernel_radial_hasDerivAt 1 M (by positivity)).deriv]
  have hI : (∫ u in Ioi 0, u ^ 2 * F u * deriv F u / (u + 1 ^ 2)) =
      -(1 / 2 : ℝ) * ∫ u in Ioi 0, u ^ 2 * kernel 1 M u ^ 2 / ((u + 1) * sqrt (u + M ^ 2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [hF u hu.le, hd u hu]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change -1 ^ 2 / (4 * Real.pi ^ 2) *
    (∫ u in Ioi 0, u ^ 2 * F u * deriv F u / (u + 1 ^ 2)) = _
  rw [hI]
  ring

def wardUnitScaledIntegrand (M x : ℝ) : ℝ :=
  (x ^ 2 / 4 + M * x) ^ 2 / (x ^ 2 / 4 + M * x + 1) * exp (-x)

theorem oqed_unit_kappa_scaled_integral {M : ℝ} (hM : 0 ≤ M) :
    qedKappa (kernel 1 M) 1 1 =
      (8 * Real.pi ^ 2)⁻¹ * ∫ x in Ioi 0, wardUnitScaledIntegrand M x := by
  let G := fun u : ℝ => u ^ 2 * kernel 1 M u ^ 2 / ((u + 1) * sqrt (u + M ^ 2))
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (crossoverQuadraticShift_hasDerivAt M y).hasDerivWithinAt)
    (crossoverQuadraticShift_strictMono hM).injOn G
  rw [crossoverQuadraticShift_image hM] at hj
  have hpoint (y : ℝ) (hy : 0 < y) :
      |2 * (y + M)| • G (crossoverQuadraticShift M y) =
        2 * wardUnitScaledIntegrand M (2 * y) := by
    have hyM : 0 < y + M := add_pos_of_pos_of_nonneg hy hM
    have hU : 0 < crossoverQuadraticShift M y + 1 := by
      unfold crossoverQuadraticShift
      positivity
    dsimp only [G]
    rw [abs_of_pos (by positivity), kernel_crossoverQuadraticShift hM hy, smul_eq_mul]
    have hs : sqrt (crossoverQuadraticShift M y + M ^ 2) = y + M := by
      rw [show crossoverQuadraticShift M y + M ^ 2 = (y + M) ^ 2 by unfold crossoverQuadraticShift; ring,
        sqrt_sq hyM.le]
    rw [hs, ← exp_nat_mul]
    unfold wardUnitScaledIntegrand crossoverQuadraticShift
    have hd : (2 * y) ^ 2 / 4 + M * (2 * y) + 1 = y ^ 2 + 2 * M * y + 1 := by ring
    rw [hd]
    have he : (2 : ℝ) * -y = -(2 * y) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    field_simp [hyM.ne']
    ring
  have hI : (∫ u in Ioi 0, G u) = ∫ x in Ioi 0, wardUnitScaledIntegrand M x := by
    rw [hj]
    calc
      _ = ∫ y in Ioi 0, 2 * wardUnitScaledIntegrand M (2 * y) :=
        setIntegral_congr_fun measurableSet_Ioi hpoint
      _ = _ := by
        rw [integral_const_mul, integral_comp_mul_left_Ioi (wardUnitScaledIntegrand M) 0 (by norm_num : (0 : ℝ) < 2)]
        simp only [mul_zero, smul_eq_mul]
        ring
  rw [oqed_unit_kappa_derivative_radial hM]
  change (8 * Real.pi ^ 2)⁻¹ * (∫ u in Ioi 0, G u) = _
  rw [hI]

theorem wardUnitScaledIntegrand_integral {M : ℝ} (hM : 0 ≤ M) :
    (∫ x in Ioi 0, wardUnitScaledIntegrand M x) =
      M - 1 / 2 + 4 * wardQuadraticStieltjes (4 * M) := by
  have h0 : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using crossoverNatExpIntegrable 0
  have h1 : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by
    simpa only [pow_one] using crossoverNatExpIntegrable 1
  have h2 := crossoverNatExpIntegrable 2
  have hJ := wardQuadraticStieltjes_integrable (show 0 ≤ 4 * M by positivity)
  have he : ∀ x ∈ Ioi (0 : ℝ), wardUnitScaledIntegrand M x =
      ((1 / 4 : ℝ) * (x ^ 2 * exp (-x)) + M * (x * exp (-x)) - exp (-x)) +
        4 * (exp (-x) / (x ^ 2 + (4 * M) * x + 4)) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hden : x ^ 2 + 4 * M * x + 4 ≠ 0 := by positivity
    have hden' : x ^ 2 / 4 + M * x + 1 ≠ 0 := by positivity
    unfold wardUnitScaledIntegrand
    field_simp [hden, hden']
    ring
  have hab := integral_add (h2.const_mul (1 / 4 : ℝ)) (h1.const_mul M)
  have hsub := integral_sub ((h2.const_mul (1 / 4 : ℝ)).add (h1.const_mul M)) h0
  have hadd := integral_add (((h2.const_mul (1 / 4 : ℝ)).add (h1.const_mul M)).sub h0) (hJ.const_mul 4)
  simp only [Pi.add_apply, Pi.sub_apply] at hab hsub hadd
  rw [setIntegral_congr_fun measurableSet_Ioi he, hadd, hsub, hab,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have he0 := crossoverNatExpIntegral 0
  have he1 := crossoverNatExpIntegral 1
  have he2 := crossoverNatExpIntegral 2
  norm_num only [pow_zero, one_mul, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, mul_one] at he0 he1 he2
  rw [he0, he1, he2]
  unfold wardQuadraticStieltjes
  ring

theorem oqed_unit_kappa_quadratic_stieltjes {M : ℝ} (hM : 0 ≤ M) :
    qedKappa (kernel 1 M) 1 1 =
      (2 * M - 1 + 8 * wardQuadraticStieltjes (4 * M)) / (16 * Real.pi ^ 2) := by
  rw [oqed_unit_kappa_scaled_integral hM, wardUnitScaledIntegrand_integral hM]
  ring

end UV
