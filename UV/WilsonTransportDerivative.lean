import UV.ContinueWilsonGaugeLink
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Translate both ends of one oriented straight link in an arbitrary
unit direction. Proper length h and each unit vector stay fixed. -/
noncomputable section
open Set Filter MeasureTheory UV.SectorPlane
namespace UV.LinkCurvature

abbrev V := UnitVector OSFourSpace
def line (B : WilsonConnection) (x : OSFourSpace) (v : V) (h : ℝ) :=
  ∫ t in (0:ℝ)..h, B (x+t • v.val) v.val
def gradient (B : WilsonConnection) (x : OSFourSpace) (u v : V) :=
  fderiv ℝ B x u.val v.val

variable {B : WilsonConnection}

theorem component (hB : ContDiff ℝ 1 B) (x : OSFourSpace) (u v : V) (a : ℝ) :
    HasDerivAt (fun s => B (x+s • u.val) v.val) (gradient B (x+a • u.val) u v) a := by
  have h : HasDerivAt (fun s => x+s • u.val) u.val a := by
    simpa using ((hasDerivAt_id' a).smul_const u.val).const_add x
  have hd := (hB.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt a h
  exact (ContinuousLinearMap.apply ℝ ℝ v.val).hasFDerivAt.comp_hasDerivAt a hd

theorem gradient_continuous (hB : ContDiff ℝ 1 B) (u v : V) :
    Continuous (fun x => gradient B x u v) :=
  ((hB.continuous_fderiv le_rfl).clm_apply continuous_const).clm_apply continuous_const

theorem translated (hB : ContDiff ℝ 1 B) (x : OSFourSpace) (u v : V) (h : ℝ) :
    HasDerivAt (fun a : ℝ => line B (x+a • u.val) v h)
      (∫ t in (0:ℝ)..h, gradient B (x+t • v.val) u v) 0 := by
  let F := fun (a t : ℝ) => B (x+a • u.val+t • v.val) v.val
  let G := fun (a t : ℝ) => gradient B (x+a • u.val+t • v.val) u v
  have d (a t : ℝ) : HasDerivAt (fun b => F b t) (G a t) a := by
    simpa only [F,G,add_right_comm x (t • v.val)] using component hB (x+t • v.val) u v a
  have cf (a : ℝ) : Continuous (F a) := by
    exact (hB.continuous.comp (show Continuous fun t : ℝ => x+a • u.val+t • v.val by
      fun_prop)).clm_apply continuous_const
  have cg : Continuous (Function.uncurry G) := (gradient_continuous hB u v).comp
    (show Continuous fun z : ℝ × ℝ => x+z.1 • u.val+z.2 • v.val by fun_prop)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_uIcc (a:=0) (b:=h))).exists_bound_of_continuousOn cg.continuousOn
  have bd : ∀ᵐ t : ℝ, t ∈ uIoc (0:ℝ) h → ∀ a ∈ Metric.ball (0:ℝ) 1, ‖G a t‖ ≤ C := by
    refine Eventually.of_forall fun t ht a ha => hC (a,t) ?_
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt] at ha
    exact ⟨⟨ha.1.le,ha.2.le⟩,ht.1.le,ht.2⟩
  have g0 : Continuous (G 0) := cg.comp (continuous_const.prodMk continuous_id)
  have H := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun _ => C) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun a => (cf a).aestronglyMeasurable)
    ((cf 0).intervalIntegrable ..) g0.aestronglyMeasurable bd
    (continuous_const.intervalIntegrable ..) (Eventually.of_forall fun t _ a _ => d a t)).2
  simpa [G,F,line] using H

end UV.LinkCurvature
