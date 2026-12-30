import UV.FreePrimitive
import UV.FreeAction

/-! The constructed solution lies in the original finite-action class and attains the sharp constant. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem cost_int (H : normal C) :
    IntegrableOn (fun r => deriv (tangent C) r ^ 2 / best C r) (Icc (0:ℝ) 1) := by
  have h := ((w_tip H).pow 2).mul (best_tip H)
  have hc := ((w_cont_on H).pow 2).mul ((best_cont H).mono Ioc_subset_Icc_self)
  have hi : IntegrableOn (fun r => w C r^2*best C r) (Icc (0:ℝ) 1) := by
    refine removable hc (h.congr' ?_)
    filter_upwards [inside] with r hr
    have hp := hr.1
    field_simp
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine (hi.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro r hr
  have hp := best_pos H hr
  simp only [(dTangent H hr).deriv]
  field_simp

theorem best_admissible (H : normal C) : SourceFiniteCurvatureProfile (best C) (tangent C) := by
  refine ⟨best_cont H,tangent_cont H,fun _ hr => dBest H (Ioo_subset_Ioc_self hr),
    by simp [best],by simp [tangent],best_outer H,fun _ hr => best_pos H (Ioo_subset_Ioc_self hr),
      ?_,cost_int H⟩
  intro a b ha hab hb
  have hs : Icc a b ⊆ Ioc (0:ℝ) 1 := fun _ hr => sub ha hb.le hr
  exact smooth_ac hab (((w_cont_on H).mono hs).mul
    ((best_cont H).mono (hs.trans Ioc_subset_Icc_self))) (fun _ hr => dTangent H (hs hr))

theorem attains (H : normal C) : curvatureAction (best C) (deriv (tangent C)) 1=2*√C := by
  rw [free_action (best_admissible H) H,integral_Icc_eq_integral_Ioc]
  have he : EqOn (excess C (best C) (tangent C)) (fun _ => (0:ℝ)) (Ioc 0 1) := by
    intro r hr
    simp [excess,(dTangent H hr).deriv]
  simp [setIntegral_congr_fun measurableSet_Ioc he]

end UV.FreeSlope
