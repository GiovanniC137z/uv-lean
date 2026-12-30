import Mathlib.MeasureTheory.Function.JacobianOneDim
import UV.MarkAverage

/-! Change of variables on each half of the charged cut. The Jacobian degenerates only at the midpoint, which carries no mass. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


def betaCut (t : ℝ) := √(1-1/t)
def cut (t u : ℝ) := u*(1-u)*ballMark (√(4*t*(u*(1-u))-1))^2

theorem half_cut (ht : 1<t) :
    (∫ v in Ioc 0 (t-1),num t v) =
    16*t^2 * (∫ u in (1-betaCut t)/2..1/2,cut t u) := by
  have hp : 0<t := by linarith
  let a := (1-betaCut t)/2
  let f := fun u => 4*t*(u*(1-u))-1
  let g := fun u => 4*t*(1-2*u)
  have hb : 0<1-1/t := sub_pos.mpr ((div_lt_one hp).mpr ht)
  have ha : a ≤ 1/2 := by unfold a betaCut;linarith [sqrt_nonneg (1-1/t)]
  have h₀ : f a = 0 := by
    unfold f a betaCut
    have h := sq_sqrt hb.le
    have he := congrArg (fun z => t*z) h
    dsimp at he
    rw [show t*(1-1/t)=t-1 by field_simp] at he
    linear_combination -he
  have h₁ : f (1/2) = t-1 := by unfold f;ring
  have hm : StrictMonoOn f (Icc a (1/2)) := by
    intro x _ y hy hxy
    unfold f
    have h : 0<1-x-y := by linarith [hy.2]
    linarith [mul_pos (mul_pos hp (sub_pos.mpr hxy)) h]
  have hi : f '' Ioo a (1/2) = Ioo 0 (t-1) := by
    rw [←h₀,←h₁]
    refine subset_antisymm hm.image_Ioo_subset ?_
    intro v hv
    obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc ha (by unfold f;fun_prop : ContinuousOn f (Icc a (1/2))) (Ioo_subset_Icc_self hv)
    exact ⟨u,⟨hu.1.lt_of_ne (fun h => hv.1.ne (congrArg f h)),hu.2.lt_of_ne (fun h => hv.2.ne (congrArg f h))⟩,rfl⟩
  have hd (u : ℝ) (_ : u∈Ioo a (1/2)) : HasDerivWithinAt f (g u) (Ioo a (1/2)) u := by
    apply HasDerivAt.hasDerivWithinAt
    unfold f g
    convert (((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).const_mul (4*t)).sub_const 1 using 1
    ring
  rw [intervalIntegral.integral_of_le ha,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (hm.injOn.mono Ioo_subset_Icc_self) (num t),
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu' : 0<1-2*u := by linarith [hu.2]
  have he : 1-(1+f u)/t=(1-2*u)^2 := by unfold f;field_simp;ring
  have hg : 0<g u := by unfold g;positivity
  dsimp only
  rw [smul_eq_mul,abs_of_pos hg,num,w,he,sqrt_sq hu'.le]
  unfold g f cut
  field_simp
  ring


theorem pair_ratio (ht : 1<t) :
    (1/(2*π^2) * (∫ u in (1-betaCut t)/2..(1+betaCut t)/2,cut t u)) /
     (betaCut t*(1+1/(2*t))/(12*π^2)) = R t := by
  have hp : 0<t := by linarith
  have hc : Continuous ballMark := by
    rw [show ballMark = fun v : ℝ => (RestShell.cosineLaw v).re from
      funext fun v => by rw [RestShell.cosineLaw_real,Complex.ofReal_re]]
    exact Complex.continuous_re.comp (RestShell.cosineLaw_entire.continuous.comp Complex.continuous_ofReal)
  have hs : Continuous (cut t) := by unfold cut;fun_prop
  let a := (1-betaCut t)/2
  have hd : (∫ u in 1/2..(1+betaCut t)/2,cut t u) = ∫ u in a..1/2,cut t u := by
    have h := intervalIntegral.integral_comp_sub_left (a:=a) (b:=1/2) (cut t) 1
    rw [show (1:ℝ)-1/2=1/2 by ring,show 1-a=(1+betaCut t)/2 by unfold a;ring] at h
    have h' (u : ℝ) : cut t (1-u) = cut t u := by
      unfold cut
      rw [show (1-u)*(1-(1-u))=u*(1-u) by ring]
    simpa only [h'] using h.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=1/2) (hs.intervalIntegrable ..)
    (hs.intervalIntegrable ..),hd]
  change _ = (∫ v in Ioc 0 (t-1),num t v)/den t
  rw [half_cut ht,(denominator ht).2]
  dsimp [a,betaCut]
  have hπ := pi_pos
  have hb := sub_pos.mpr ((div_lt_one hp).mpr ht)
  field_simp
  ring

end UV.MarkThreshold
