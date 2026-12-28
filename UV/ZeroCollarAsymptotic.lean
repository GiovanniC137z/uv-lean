import UV.ZeroCollarRescale
import UV.ZeroCollarComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Relative heat trace for arbitrary real holonomy, constructed from the radial eigenmodes. The bilateral tail estimate removes the radial comparison error before the time parameter is changed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

variable (S : Family) {a : ℝ}

def relative (t a : ℝ) := loss (heat S t) a

theorem approximate_limit (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    Tendsto (fun s => loss (approx s) a) (𝓝[>] (0:ℝ)) (𝓝 (quarticHolonomyConstant a)) := by
  apply (proxy_limit ha).congr'
  exact .of_forall fun s => (sampled_scale (F:=fun x => proxy x (s^8)) (s^3) a).symm

theorem relative_scaled (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    Tendsto (fun s : ℝ => s^3*relative S (s^8) a) (𝓝[>] 0)
      (𝓝 (quarticHolonomyConstant a)) := by
  have h := (relative_comparison S a).add (approximate_limit ha)
  simp only [sub_add_cancel,zero_add] at h
  apply h.congr'
  exact .of_forall fun s => sampled_scale (F:=heat S (s^8)) (s^3) a

theorem root_time :
    Tendsto (fun t : ℝ => t^(1/8:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  have h := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/8)).tendsto 0
  rw [Real.zero_rpow (by norm_num : (1/8:ℝ)≠0)] at h
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_mem
    (h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Real.rpow_pos_of_pos ht _

theorem relative_limit (ha : ∀ m : ℤ,a≠(m:ℝ)) :
    Tendsto (fun t : ℝ => t^(3/8:ℝ)*relative S t a)
      (𝓝[>] 0) (𝓝 (quarticHolonomyConstant a)) := by
  apply ((relative_scaled S ha).comp root_time).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  simp only [Function.comp_apply,←Real.rpow_mul_natCast ht'.le,
    show (1/8:ℝ)*(3:ℕ)=3/8 by norm_num,show (1/8:ℝ)*(8:ℕ)=1 by norm_num,Real.rpow_one]

theorem integer_relative (t : ℝ) (m : ℤ) : relative S t m=0 := by
  have h := angular_period (heat S t) 0 m
  rw [zero_add] at h
  rw [relative,loss,h,sub_self]

theorem bare_divergence (ha : ∀ m : ℤ,a≠(m:ℝ)) {T : ℝ} (hT : 0<T) :
    ¬IntegrableOn (fun t => relative S t a/t) (Ioc 0 T) :=
  quarticRelativeProperTime_not_integrable (D:=fun t => relative S t a) ha hT
    (relative_limit S ha)

end UV.QuarticTrace