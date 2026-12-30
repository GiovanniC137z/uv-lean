import UV.MovingBarrier

/-! One inverse-square primitive controls both the action and the radial clock. The bound is uniform in the switch radius. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


theorem inverse_area {a : ℝ} (ha : a≤1) (hp : 0<a+h) (hk : 0≤K) :
    IntervalIntegrable (fun y => K/(y+h)^2) volume a 1 ∧
    (∫ y in a..(1:ℝ),K/(y+h)^2) ≤ K/(a+h) := by
  have hh : ∀ y∈Icc a 1, y+h≠0 :=
    fun y hy => (hp.trans_le (add_le_add_right hy.1 _)).ne'
  have hi : IntervalIntegrable (fun y => K/(y+h)^2) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
      fun y hy => pow_ne_zero _ (hh _ hy)
  refine ⟨hi,?_⟩
  have h0 : ContinuousOn (fun y => -K*(y+h)⁻¹) (Icc a 1) :=
    continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.inv₀ hh)
  have hd : ∀ y∈Ioo a 1, HasDerivAt (fun y => -K*(y+h)⁻¹) (K/(y+h)^2) y := by
    intro y hy
    have H := ((hasDerivAt_inv (hh _ (Ioo_subset_Icc_self hy))).comp y
      ((hasDerivAt_id' y).add_const h)).const_mul (-K)
    simpa only [Function.comp_def,div_eq_mul_inv,mul_one,neg_mul_neg] using H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha h0 hd hi,div_eq_mul_inv]
  have h1 := mul_nonneg hk (inv_nonneg.mpr (show 0≤1+h by linarith))
  linarith only [h1]

theorem clock_le (hf : Continuous F) (fp : ∀ y : ℝ,0<y→0<F y) (hc : 0<c) (hh : 0<h)
    (hr : r∈Icc h 1) (hl : ∀ y∈Icc h 1,c*y^2 ≤ F y) :
    profileClock F r ≤ c⁻¹/h := by
  have hr0 := hh.trans_le hr.1
  obtain ⟨hi,ha⟩ := inverse_area (h:=0) hr.2 (by simpa using hr0) (inv_nonneg.mpr hc.le)
  simp only [add_zero] at hi ha
  rw [profileClock,if_pos hr0]
  refine (intervalIntegral.integral_mono_on hr.2
    (profile_inverse_intervalIntegrable F hf fp hr0) hi ?_).trans
    (ha.trans (div_le_div_of_nonneg_left (by positivity) hh hr.1))
  intro y hy
  rw [div_eq_mul_inv,←mul_inv]
  exact one_div_le_one_div_of_le (mul_pos hc (sq_pos_of_pos (hr0.trans_le hy.1)))
    (hl y ⟨hr.1.trans hy.1,hy.2⟩) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le

end UV.MovingCollar
