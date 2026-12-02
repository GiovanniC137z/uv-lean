import UV.WardBoundaryDecay
import UV.WardLaplaceDerivative
import UV.GeneralQED
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual integration by parts for the CM Ward coefficient. Its
derivative integral and both endpoint limits are proved from the source
finite-measure and squared-profile hypotheses. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace UV

def qedBoundaryWeight (m u : ℝ) : ℝ := u ^ 2 / (u + m ^ 2)

theorem qedBoundaryWeight_bounds (m : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ qedBoundaryWeight m u ∧ qedBoundaryWeight m u ≤ u := by
  have hd : 0 < u + m ^ 2 := by positivity
  constructor
  · unfold qedBoundaryWeight
    positivity
  · unfold qedBoundaryWeight
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hu.le (sq_nonneg m)]

theorem qedBoundaryWeight_hasDerivAt (m : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (qedBoundaryWeight m)
      (u * (u + 2 * m ^ 2) / (u + m ^ 2) ^ 2) u := by
  have hd : u + m ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((hasDerivAt_id u).pow 2).div
    ((hasDerivAt_id u).add_const (m ^ 2)) hd
  convert h using 1
  dsimp
  ring

theorem wardLaplaceKernel_deriv_nonpos
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    deriv (wardLaplaceKernel ρ a) u ≤ 0 := by
  rw [(wardLaplaceKernel_hasDerivAt ρ hp ha hu).deriv]
  have hn : 0 ≤ ∫ τ : ℝ, τ * exp (-τ * (a ^ 2 * u)) ∂ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [hp] with τ hτ
    positivity
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (sq_nonneg a)

theorem wardLaplaceKernel_half_square_integrable
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    IntegrableOn (fun u => wardLaplaceKernel ρ a (u / 2) ^ 2) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun u => wardLaplaceKernel ρ a u ^ 2) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    (by simpa only [mul_zero] using hi)
  simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using h

theorem ward_derivative_density_bound
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (m : ℝ) :
    0 ≤ qedBoundaryWeight m u * wardLaplaceKernel ρ a u *
        (-deriv (wardLaplaceKernel ρ a) u) ∧
    qedBoundaryWeight m u * wardLaplaceKernel ρ a u *
        (-deriv (wardLaplaceKernel ρ a) u) ≤
      (2 / exp 1) * wardLaplaceKernel ρ a (u / 2) ^ 2 := by
  have hw := qedBoundaryWeight_bounds m hu
  have hF := (wardLaplaceKernel_mass_bounds ρ hp a u).1
  have hH := (wardLaplaceKernel_mass_bounds ρ hp a (u / 2)).1
  have hd := neg_nonneg.mpr (wardLaplaceKernel_deriv_nonpos ρ hp ha hu)
  have hmono := wardLaplaceKernel_antitone_nonnegative ρ hp a (half_pos hu).le
    (show u / 2 ≤ u by linarith)
  have hsharp := wardLaplaceKernel_scaled_derivative_bound ρ hp ha hu
  refine ⟨mul_nonneg (mul_nonneg hw.1 hF) hd, ?_⟩
  calc
    _ ≤ u * wardLaplaceKernel ρ a u * (-deriv (wardLaplaceKernel ρ a) u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hF) hd
    _ = wardLaplaceKernel ρ a u * (-u * deriv (wardLaplaceKernel ρ a) u) := by ring
    _ ≤ wardLaplaceKernel ρ a u * ((2 / exp 1) * wardLaplaceKernel ρ a (u / 2)) :=
      mul_le_mul_of_nonneg_left hsharp hF
    _ ≤ (2 / exp 1) * wardLaplaceKernel ρ a (u / 2) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hmono
        (mul_nonneg (by positivity : 0 ≤ 2 / exp 1) hH)
      nlinarith

/-- Absolute convergence of the derivative representation is a conclusion,
including CM profiles with a cusp at zero. -/
theorem ward_derivative_density_integrable
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    IntegrableOn (fun u => qedBoundaryWeight m u * wardLaplaceKernel ρ a u *
      (-deriv (wardLaplaceKernel ρ a) u)) (Ioi 0) := by
  apply ((wardLaplaceKernel_half_square_integrable ρ a hi).const_mul (2 / exp 1)).mono'
  · apply Measurable.aestronglyMeasurable
    have hF := (wardLaplaceKernel_continuous ρ hp a).measurable
    unfold qedBoundaryWeight
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hb := ward_derivative_density_bound ρ hp ha hu m
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2

theorem ward_boundary_density_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a m : ℝ) :
    Tendsto (fun u => qedBoundaryWeight m u * wardLaplaceKernel ρ a u ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (g := fun u : ℝ => u * (ρ.real univ) ^ 2)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_nonneg (qedBoundaryWeight_bounds m hu).1 (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hF := wardLaplaceKernel_mass_bounds ρ hp a u
    have hb := pow_le_pow_left₀ hF.1 hF.2 2
    exact mul_le_mul (qedBoundaryWeight_bounds m hu).2 hb (sq_nonneg _)
      hu.le
  have ht : Tendsto (fun u : ℝ => u * (ρ.real univ) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0)).mul_const ((ρ.real univ) ^ 2))
  exact ht.mono_left nhdsWithin_le_nhds

theorem ward_boundary_density_infty
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a m : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    Tendsto (fun u => qedBoundaryWeight m u * wardLaplaceKernel ρ a u ^ 2)
      atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun u : ℝ => u * wardLaplaceKernel ρ a u ^ 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mul_nonneg (qedBoundaryWeight_bounds m hu).1 (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mul_le_mul_of_nonneg_right (qedBoundaryWeight_bounds m hu).2 (sq_nonneg _)
  exact wardLaplaceKernel_square_mul_tendsto_zero ρ hp a hi

theorem ward_derivative_integration_by_parts
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    (∫ u in Ioi 0, (u * (u + 2 * m ^ 2) / (u + m ^ 2) ^ 2) * wardLaplaceKernel ρ a u ^ 2) =
      -2 * ∫ u in Ioi 0,
        u ^ 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u / (u + m ^ 2) := by
  have hF := (wardLaplaceKernel_continuous ρ hp a).measurable
  have hder := ward_derivative_density_integrable ρ hp ha m hi
  have hvi : IntegrableOn (fun u => qedBoundaryWeight m u *
      (2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u)) (Ioi 0) := by
    apply (hder.const_mul (-2)).congr
    filter_upwards with u
    ring
  have hvd (u : ℝ) (hu : u ∈ Ioi 0) :
      HasDerivAt (fun v => wardLaplaceKernel ρ a v ^ 2)
        (2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u) u := by
    have hd := (wardLaplaceKernel_hasDerivAt ρ hp ha hu).differentiableAt.hasDerivAt.pow 2
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd
  have he := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := qedBoundaryWeight m) (u' := fun u => u * (u + 2 * m ^ 2) / (u + m ^ 2) ^ 2)
    (v := fun u => wardLaplaceKernel ρ a u ^ 2)
    (v' := fun u => 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u)
    (fun u hu => qedBoundaryWeight_hasDerivAt m hu) hvd hvi
    (qedKappa_density_integrable hF hi m)
    (ward_boundary_density_zero ρ hp a m) (ward_boundary_density_infty ρ hp a m hi)
  simp only [zero_sub] at he
  have hid : (∫ u in Ioi 0, qedBoundaryWeight m u *
      (2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u)) =
      2 * ∫ u in Ioi 0,
        u ^ 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u / (u + m ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    unfold qedBoundaryWeight
    ring
  linarith

/-- The literal source eq:general-Ward-obstruction-derivative. -/
theorem qedKappa_laplace_derivative_formula
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m e : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0)) :
    qedKappa (wardLaplaceKernel ρ a) m e =
      -e ^ 2 / (4 * π ^ 2) * ∫ u in Ioi 0,
        u ^ 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u / (u + m ^ 2) := by
  unfold qedKappa
  rw [ward_derivative_integration_by_parts ρ hp ha m hi]
  ring

end UV
