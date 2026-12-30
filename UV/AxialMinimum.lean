import UV.AxialFloor

/-! The minimizer for each mode, including zero frequency, and its exact energy. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

def harmonic (b g z : ℝ) := g*exp (-b*z)

theorem harmonic_deriv (b g z : ℝ) : HasDerivAt (harmonic b g) (-b*harmonic b g z) z := by
  apply ((((hasDerivAt_id' z).const_mul (-b)).exp).const_mul g).congr_deriv
  unfold harmonic
  ring

theorem harmonic_density (b g : ℝ) :
    density b (harmonic b g) = fun z => (2*b^2*g^2)*exp (-(2*b)*z) := by
  funext z
  rw [density,(harmonic_deriv b g z).deriv,harmonic,
    show -(2*b)*z = -b*z + -b*z by ring,exp_add]
  ring

theorem harmonic_attains (hb : 0≤b) (g : ℝ) :
    Admitted b (harmonic b g) ∧ harmonic b g 0=g ∧
      (∫ z in Ioi 0, density b (harmonic b g) z)=b*g^2 := by
  have hc (t : ℝ) (ht : 0<t) : AbsolutelyContinuousOnInterval (harmonic b g) 0 t :=
    WeightedRadialCurvatureSource.smooth_ac (g:=fun z => -b*harmonic b g z) ht.le
      (by unfold harmonic;fun_prop) (fun z _ => harmonic_deriv b g z)
  refine ⟨⟨hc,?_⟩,by simp [harmonic],?_⟩
  · rw [harmonic_density]
    rcases hb.eq_or_lt with h|h
    · simp [←h]
    exact (integrableOn_exp_mul_Ioi (by linarith : -(2*b)<0) 0).const_mul _
  rw [harmonic_density]
  rcases hb.eq_or_lt with h|h
  · simp [←h]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(2*b)<0) 0,mul_zero,exp_zero]
  field_simp

theorem action_eq (h : Admitted b v) :
    action b v=ENNReal.ofReal (∫ z in Ioi 0,density b v z) :=
  (ofReal_integral_eq_lintegral_ofReal h.2 (.of_forall fun z => density_nn _ _ z)).symm

theorem minimum (h : Admitted b v) (hb : 0≤b) : ENNReal.ofReal (b*(v 0)^2)≤action b v := by
  rw [action_eq h]
  exact ENNReal.ofReal_le_ofReal (lower h hb)

theorem action_harmonic (hb : 0≤b) (g : ℝ) :
    action b (harmonic b g)=ENNReal.ofReal (b*g^2) := by
  obtain ⟨h,_,he⟩ := harmonic_attains hb g
  rw [action_eq h,he]

end UV.HolonomyBoundary
