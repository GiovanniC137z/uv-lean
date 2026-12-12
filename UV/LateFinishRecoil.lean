import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact scalar reductions in the rapidity chart. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Set

/-- Pointwise reduction of the equal positive and negative recoil
denominators, using the transverse Ward relation. -/
theorem recoil_symmetric {r d : ℝ} (hr : |d|<r) (J₀ J₂ M : ℝ)
    (h : J₂= -M+(r^2-d^2)/r^2*J₀) :
    J₀/r^2-(J₂/(r*(r+d))+J₂/(r*(r-d)))/2=M/(r^2-d^2) := by
  have hr' := lt_of_le_of_lt (abs_nonneg d) hr
  have a : 0<r+d := by linarith [neg_le_abs d]
  have b : 0<r-d := by linarith [le_abs_self d]
  rw [h,sq_sub_sq]
  field_simp
  ring

/-- The logarithm in the reduced primitive is exactly linear in
rapidity, before any integration in the transfer variable. -/
theorem recoil_log {η : ℝ} (he : 0<η) (ζ : ℝ) :
    let γ := cosh ζ
    let t := cosh η-1
    let a := sinh η
    let yP := γ*t + sinh ζ*a
    let yM := γ*t - sinh ζ*a
    (arsinh (yP/√(2*t))-arsinh (yM/√(2*t)))/γ=2*ζ/γ := by
  intro γ t a yP yM
  have h : 0<sinh (η/2) := sinh_pos_iff.mpr (by positivity)
  have ht : t=2*(sinh (η/2))^2 := by
    have u := cosh_add (η/2) (η/2)
    rw [add_halves] at u
    unfold t
    nlinarith [cosh_sq_sub_sinh_sq (η/2)]
  have ha : a=2*sinh (η/2)*cosh (η/2) := by
    have u := sinh_add (η/2) (η/2)
    rw [add_halves] at u
    unfold a
    linarith
  have s : √(2*t)=2*sinh (η/2) := by
    rw [show 2*t=(2*sinh (η/2))^2 by rw [ht]; ring,Real.sqrt_sq (by positivity)]
  have p : yP/√(2*t)=sinh (η/2+ζ) := by
    unfold yP γ
    rw [s,ht,ha,sinh_add]
    field_simp
  have m : yM/√(2*t)=sinh (η/2-ζ) := by
    unfold yM γ
    rw [s,ht,ha,sinh_sub]
    field_simp
  rw [p,m,arsinh_sinh,arsinh_sinh]
  ring

/-- Exact angular integral in the limiting blocked Coulomb density. -/
theorem blocked_angular {η : ℝ} (he : 0<η) :
    (∫ u in (-1:ℝ)..1, sinh η*(cosh η+sinh η*u)/(1+cosh η+sinh η*u)^2) =
      η-tanh (η/2) := by
  let d := fun u => 1+cosh η+sinh η*u
  have du : d 1=1+exp η := by unfold d; rw [cosh_eq,sinh_eq]; ring
  have dl : d (-1)=1+exp (-η) := by unfold d; rw [cosh_eq,sinh_eq]; ring
  have hd (u) (hu : u ∈ uIcc (-1:ℝ) 1) : 0<d u := by
    rw [uIcc_of_le (by norm_num)] at hu
    have h : 0<d (-1) := by rw [dl]; positivity
    unfold d at *
    nlinarith [sinh_pos_iff.mpr he,hu.1]
  have der (u) (hu : u ∈ uIcc (-1:ℝ) 1) : HasDerivAt (fun u => log (d u)+(d u)⁻¹)
      (sinh η*(cosh η+sinh η*u)/(1+cosh η+sinh η*u)^2) u := by
    have hp := hd u hu
    have a : HasDerivAt d (sinh η) u := by
      simpa [d] using ((hasDerivAt_id' u).const_mul (sinh η)).const_add (1+cosh η)
    convert (a.log hp.ne').add (a.inv hp.ne') using 1
    unfold d at *
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hp := hd t ht
    unfold d at hp
    fun_prop (disch := positivity)),du,dl]
  have l : log (1+exp (-η))= -η + log (1+exp η) := by
    rw [show 1+exp (-η) = exp (-η)*(1+exp η) by rw [exp_neg];field_simp;ring,
      Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have tt : tanh (η/2)=(exp η-1)/(exp η+1) := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,Real.exp_neg,show exp η=exp (η/2)^2 by
      rw [sq,←exp_add,add_halves]]
    field_simp
  rw [l,tt,exp_neg]
  field_simp
  ring
end UV.LateFinish
