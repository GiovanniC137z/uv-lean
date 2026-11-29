import UV.RadialSingletAnnulus
import UV.RadialSingletEigenTrace

/-! The localized radial test gives a uniform lower estimate for the
trace of a genuine positive diagonal slot, once its quadratic forms are
identified with the spectral law of the annular test. -/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace ContDiff
namespace UV.RadialSinglet

private theorem ballMass_scalar (c : ℝ) (u : ℝ → ℝ) :
    ballMass (fun r => c*u r) = c^2 * ballMass u := by
  unfold ballMass
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  ring

/-- The profiles are chosen independently of the spectral parameter and
of the operator realization. The dilation R=1/(2√rate) fits inside the
unit ball even at the base zero mode, where rate=1. -/
theorem uniform_annular_rayleigh {d : ℝ} (hd : 0 < d) :
    ∃ (h g : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ g ∧ 0 < C ∧
      ∀ rate : ℝ, 1 ≤ rate →
        let R := (2*sqrt rate)⁻¹
        let H := annularDilation R h
        let G := annularDilation R g
        ballMass H = 1 ∧ ballMass G = 1 ∧
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ x ∂μ, 0 ≤ x) →
          Integrable (fun x : ℝ => x) μ →
          (∫ x : ℝ, x ∂μ) = ballMass (deriv G) →
          C*rate^(2-d) ≤ ballMass (fun r => (r^2)⁻¹*H r) * ∫ x : ℝ, (rate+x)^(-d) ∂μ := by
  obtain ⟨h,g,a,K,hs,gs,ha,hK,tests⟩ := smooth_annular_unit_tests
  refine ⟨h,g,(16*a^2)*(1+4*K)^(-d),hs,gs,mul_pos (by positivity)
    (rpow_pos_of_pos (by positivity) _),?_⟩
  intro rate hr R H G
  have hr' : 0 < rate := zero_lt_one.trans_le hr
  have hroot : 1 ≤ sqrt rate := by simpa using sqrt_le_sqrt hr
  have hR : 0 < R := inv_pos.mpr (by positivity)
  have cap : 2*R ≤ 1 := by
    change 2*(2*sqrt rate)⁻¹ ≤ 1
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  have hRsq : (R^2)⁻¹ = 4*rate := by
    dsimp [R]; rw [inv_pow,inv_inv,mul_pow,sq_sqrt hr'.le]; ring
  obtain ⟨_,hn,gn,weight,energy⟩ := tests R hR cap
  refine ⟨hn,gn,?_⟩
  intro μ hprob hpos hi hm
  have form : (∫ x : ℝ, x ∂μ) = 4*K*rate := by
    rw [hm,energy,div_eq_mul_inv,hRsq]; ring
  have mass : ballMass (fun r => (r^2)⁻¹*H r) = (16*a^2)*rate^2 := by
    rw [funext weight,ballMass_scalar,gn,div_eq_mul_inv,hRsq]; ring
  exact annular_resolvent_lower μ hr' hd (by positivity : 0 ≤ 4*K)
    (by positivity : 0 ≤ 16*a^2) hpos hi form.le mass.ge

/-- The second spectral step applies to an arbitrary unit vector whose
Rayleigh quotient is the localized quadratic form. No trace-power bound
on the slot is an input. -/
theorem slot_trace_power_lower {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (basis : HilbertBasis ι ℂ H) (B : H →L[ℂ] H) (s : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (htr : Summable s) (v : H) (hv : ‖v‖ = 1)
    (diag : ∀ i, basis.repr (B v) i = (s i : ℂ)*basis.repr v i)
    {C rate d : ℝ} (hC : 0 ≤ C) (hr : 0 < rate)
    (hRay : C*rate^(2-d) ≤ (⟪v,B v⟫_ℂ).re) {j : ℕ} (hj : 0 < j) :
    C^j*rate^((j:ℝ)*(2-d)) ≤ ∑' i, (s i)^j := by
  have h := (pow_le_pow_left₀ (mul_nonneg hC (rpow_nonneg hr.le _)) hRay j).trans
    (unit_rayleigh_le_trace_power basis B s hs htr j hj v hv diag)
  rwa [mul_pow,←rpow_mul_natCast hr.le,mul_comm (2-d)] at h

end UV.RadialSinglet
