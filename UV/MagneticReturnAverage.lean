import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth uniform-duration averages. This also handles the removable
origin of the magnetic return characteristic without dividing by x. -/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace UV.MagneticReturn

def avg (F : ℝ → ℝ → ℝ) (x : ℝ) := ∫ t in Ioc (0:ℝ) 1, F x t

theorem avg_int {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) (x : ℝ) :
    IntegrableOn (F x) (Ioc 0 1) :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem avg_continuous {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (avg F) := by
  have H := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hf 0 1
  simp only [intervalIntegral.integral_of_le zero_le_one] at H
  exact H

theorem avg_deriv {F D : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry D))
    (he : ∀ x t, HasDerivAt (fun y => F y t) (D x t) x) (x : ℝ) :
    HasDerivAt (avg F) (avg D x) x := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=x-1) (b:=x+1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn hd.continuousOn
  have hb : IntegrableOn (fun _ : ℝ => B) (Ioc 0 1) :=
    integrableOn_const (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) zero_lt_one
    (.of_forall fun y => (avg_int hf y).aestronglyMeasurable) (avg_int hf x)
    (avg_int hd x).aestronglyMeasurable ?_ hb (.of_forall fun t y _ => he y t)).2
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht y hy
  rw [mem_ball,Real.dist_eq,abs_lt] at hy
  exact hB (y,t) ⟨⟨by dsimp; linarith [hy.1],by dsimp; linarith [hy.2]⟩,ht.1.le,ht.2⟩

theorem avg_one : (∫ _ in Ioc (0:ℝ) 1, (1:ℝ)) = 1 := by simp

theorem avg_square : (∫ t in Ioc (0:ℝ) 1, t^2) = 1/3 := by
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

theorem avg_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, |f t| ≤ g t) :
    |∫ t in Ioc (0:ℝ) 1, f t| ≤ ∫ t in Ioc (0:ℝ) 1, g t := by
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hb t ht

end UV.MagneticReturn
