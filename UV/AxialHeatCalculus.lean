import UV.AxialShiftPair

/-! Uniform scalar Taylor estimates on the positive inverse spectrum, including arbitrarily small eigenvalues. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


def psi (t x : ℝ) := exp (-t*x⁻¹)
def slope (t x : ℝ) := t*(x⁻¹)^2*psi t x
def bend (t x : ℝ) := t^2*(x⁻¹)^4*psi t x-2*t*(x⁻¹)^3*psi t x

def slopeBudget (t : ℝ) := t*(3/t)^3
def bendBudget (t : ℝ) := t^2*(4/t)^4+2*t*(3/t)^3

theorem psi_deriv (t : ℝ) (hr : 0<r) : HasDerivAt (psi t) (slope t r) r := by
  apply ((((hasDerivAt_id' r).inv hr.ne').const_mul (-t)).exp).congr_deriv
  simp only [slope,psi,Pi.inv_apply]
  ring

theorem slope_deriv (t : ℝ) (hr : 0<r) : HasDerivAt (slope t) (bend t r) r := by
  apply (((((hasDerivAt_id' r).inv hr.ne').pow 2).const_mul t).mul (psi_deriv t hr)).congr_deriv
  simp only [slope,bend,Pi.inv_apply,Pi.pow_apply]
  ring

theorem exp_power (ht : 0<t) (hr : 0<r) (n : ℕ) (hn : 0<n) : (r⁻¹)^n*psi t r ≤ ((n:ℝ)/t)^n := by
    have hs : 0<(n:ℝ) := by exact_mod_cast hn
    have hh := pow_le_pow_left₀ (show 0≤(t*r⁻¹/(n:ℝ))*exp (-(t*r⁻¹/(n:ℝ))) by positivity)
      (exp_cost (t*r⁻¹/(n:ℝ))) n
    rw [mul_pow,←exp_nat_mul,one_pow,show (n:ℝ) * -(t*r⁻¹/n) = -t*r⁻¹ by field_simp] at hh
    have hq := mul_le_mul_of_nonneg_left hh (show 0≤((n:ℝ)/t)^n by positivity)
    rwa [←mul_assoc,←mul_pow,show (n:ℝ)/t*(t*r⁻¹/n)=r⁻¹ by field_simp,mul_one] at hq


theorem slope_pos (ht : 0<t) (hr : 0<r) : 0<slope t r := by unfold slope psi;positivity

theorem slope_le (ht : 0<t) (hr : 0<r) : slope t r ≤ slopeBudget t*r := by
  have h : (r⁻¹)^3*psi t r ≤ (3/t)^3 := by simpa using exp_power ht hr 3 (by decide)
  calc
    _ = t*((r⁻¹)^3*psi t r)*r := by unfold slope;field_simp
    _ ≤ _ := by unfold slopeBudget;gcongr

theorem bend_le (ht : 0<t) (hr : 0<r) : ‖bend t r‖≤bendBudget t := by
  have h : (r⁻¹)^3*psi t r ≤ (3/t)^3 := by simpa using exp_power ht hr 3 (by decide)
  have k : (r⁻¹)^4*psi t r ≤ (4/t)^4 := by simpa using exp_power ht hr 4 (by decide)
  have he : 0≤psi t r := (exp_pos _).le
  rw [bend]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),mul_assoc (t^2),mul_assoc (2*t)]
  unfold bendBudget
  gcongr

end UV.AxialGreen
