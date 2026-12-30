import UV.FreeTip

/-! Exact free-slope completion on any compact subinterval ending at the outer boundary. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def charge (C : ℝ) (f p : ℝ → ℝ) (r : ℝ) := 2*(w C r*p r+g C r*f r)
def sourceTerm (C : ℝ) (f p : ℝ → ℝ) (r : ℝ) := 2*w C r*deriv p r - w C r^2*f r
def excess (C : ℝ) (f p : ℝ → ℝ) (r : ℝ) := (deriv p r-w C r*f r)^2/f r

theorem dcharge (H : normal C) (hr : r∈Ioc (0:ℝ) 1) {f p : ℝ → ℝ}
    (hf : HasDerivAt f (p r) r) (hp : HasDerivAt p (deriv p r) r) :
    HasDerivAt (charge C f p) (sourceTerm C f p r) r := by
  apply ((((dw H hr).fun_mul hp).fun_add ((dg H hr).fun_mul hf)).const_mul 2).congr_deriv
  unfold sourceTerm
  ring

theorem sub {a b r : ℝ} (ha : 0<a) (hb : b≤1) (hr : r∈Icc a b) : r∈Ioc (0:ℝ) 1 :=
  ⟨ha.trans_le hr.1,hr.2.trans hb⟩

theorem w_cont_on (H : normal C) : ContinuousOn (w C) (Ioc 0 1) :=
  fun _ h => (dw H h).continuousAt.continuousWithinAt

theorem g_cont_on (H : normal C) : ContinuousOn (g C) (Ioc 0 1) :=
  fun _ h => (dg H h).continuousAt.continuousWithinAt

variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (H : normal C)
include D H

theorem calibrated (hr : r∈Ioc (0:ℝ) 1) :
    IntervalIntegrable (sourceTerm C f p) volume r 1 ∧
    (∫ s in r..1, sourceTerm C f p s) = 2*√C-charge C f p r := by
  have h : Icc r 1 ⊆ Ioc (0:ℝ) 1 := fun _ hu => sub hr.1 le_rfl hu
  have hs : uIcc r 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hr.2];exact h.trans Ioc_subset_Icc_self
  have hw := (w_cont_on H).mono h
  have hg := (g_cont_on H).mono h
  obtain ⟨hf,hp⟩ := segment_ac D hr.1 hr.2
  have hwa := smooth_ac hr.2 hg.neg (fun s h' => dw H (h h'))
  have hga := smooth_ac (g:=fun s => -(w C s)^2/2) hr.2
    ((hw.pow 2).neg.div_const _) (fun s h' => dg H (h h'))
  have hB : AbsolutelyContinuousOnInterval (charge C f p) r 1 :=
    ((hwa.fun_mul hp).fun_add (hga.fun_mul hf)).const_mul 2
  have hI : IntervalIntegrable (sourceTerm C f p) volume r 1 := by
    have hw' : ContinuousOn (w C) (uIcc r 1) := by rwa [uIcc_of_le hr.2]
    exact (((source_acceleration_integrable D).mono_set hs).intervalIntegrable.continuousOn_mul
      (continuousOn_const.mul hw')).sub (((hw'.pow 2).mul hf.continuousOn).intervalIntegrable)
  have he : charge C f p 1=2*√C := by
    simp [charge,(endpoints H).1,(endpoints H).2,D.profile_one]
  refine ⟨hI,?_⟩
  rw [← he]
  apply integral_eq_sub_of_ac_hasDeriv_ae hB hI
  filter_upwards [segment_deriv D hr.1 hr.2,ae_restrict_mem measurableSet_uIcc] with s hu hs'
  rw [uIcc_of_le hr.2] at hs'
  exact dcharge H (h hs') hu.2.2.1 hu.2.2.2

theorem local_square (hr : r∈Ioc (0:ℝ) 1) :
    IntegrableOn (excess C f p) (Icc r 1) ∧
    (∫ s in Icc r 1,excess C f p s) =
    (∫ s in Icc r 1,(deriv p s)^2/f s) - (2*√C-charge C f p r) := by
  obtain ⟨hi,he⟩ := calibrated D H hr
  have hc : IntegrableOn (sourceTerm C f p) (Icc r 1) := by
    rw [← uIcc_of_le hr.2]
    exact (intervalIntegrable_iff' (by finiteness)).mp hi
  have hE := D.action_integrable.mono_set (Icc_subset_Icc hr.1.le (le_refl (1:ℝ)))
  have heq : EqOn (excess C f p)
      (fun s => (deriv p s)^2/f s-sourceTerm C f p s) (Icc r 1) := by
    intro s hs
    have hp := source_profile_positive D (sub hr.1 le_rfl hs)
    unfold excess sourceTerm
    field_simp
    ring
  refine ⟨IntegrableOn.congr_fun (hE.sub hc) heq.symm measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc heq,integral_sub hE hc,
    integral_Icc_eq_integral_Ioc (f:=sourceTerm C f p),←intervalIntegral.integral_of_le hr.2,he]

end UV.FreeSlope
