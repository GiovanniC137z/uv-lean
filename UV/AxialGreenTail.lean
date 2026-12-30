import UV.AxialDiagonal

/-! Integrate the diagonal by the length of its common half-line, preserving the exact factor 1/5. -/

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

def drop (d v : ℝ) := exp (-(2 * |d|)*v)

theorem profile_diag (d : ℝ) (hz : 0≤z) :
    profile d z z = ∫ v in Ioc 0 z, drop d v := by
  rw [←strip_int d hz hz,min_self,←intervalIntegral.integral_of_le hz,
    ←intervalIntegral.integral_of_le hz]
  have h : strip d z z=(fun v => drop d (z-v)) := by
    funext v
    unfold strip drop
    ring_nf
  rw [h,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem depth_test (hr : 0<r) (hv : 0<v) : v≤collarDepth r ↔ r≤collarRadius v := by
  have hp := (collarRadius_in_unit_interval hv).1
  have anti {x y : ℝ} (h : 0<x) (h' : x≤y) : collarDepth y ≤ collarDepth x := by
    unfold collarDepth
    have hh := inv_anti₀ (pow_pos h 3) (pow_le_pow_left₀ h.le h' 3)
    linarith
  constructor
  · intro h
    by_contra! hc
    have ht := (pow_lt_pow_left₀ hc hp.le (by decide : (3:ℕ) ≠ 0))
    have hi := (inv_lt_inv₀ (by positivity : 0<r^3)
      (by positivity : 0<(collarRadius v)^3)).mpr ht
    have he := collarDepth_radius hv.le
    unfold collarDepth at he h
    linarith
  intro h
  exact (collarDepth_radius hv.le).symm.le.trans (anti hr h)

def window (d r v : ℝ) :=
  (Ioc 0 (collarDepth r)).indicator (fun v => ENNReal.ofReal (r^4*drop d v)) v

theorem window_mass (d : ℝ) (hr : r∈J) :
    ENNReal.ofReal (K d r r) = ∫⁻ v, window d r v := by
  have hi : IntegrableOn (drop d) (Ioc (0:ℝ) (collarDepth r)) :=
    (show Continuous (drop d) by unfold drop;fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  unfold window
  rw [K,profile_diag _ (depth_pos hr),show r^2*r^2=r^4 by ring,←integral_const_mul,
    lintegral_indicator measurableSet_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall fun _ =>
    mul_nonneg (by positivity) (exp_pos _).le)

def tail (v : ℝ) := (1+3*v)^(-5/3:ℝ)

theorem quartic_slice (hv : 0<v) :
    (∫⁻ r in Ioc (0:ℝ) (collarRadius v), ENNReal.ofReal (r^4)) =
      ENNReal.ofReal (tail v/5) := by
  have hp := (collarRadius_in_unit_interval hv).1
  have hi : IntegrableOn (fun r : ℝ => r^4) (Ioc (0:ℝ) (collarRadius v)) :=
    (continuous_id'.pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun r => by dsimp;positivity),
    ←intervalIntegral.integral_of_le hp.le,integral_pow]
  norm_num
  rw [collarRadius,tail,←rpow_mul_natCast (by positivity : 0≤1+3*v)]
  norm_num

end UV.AxialGreen
