import UV.ParityAnalyticLine

/-! Sharp scalar rim obstruction. The two lips are parameterized by
t and -t in the disk chart, with S = a(1+t²). Use only the modulus
of the upper bound, so no branch sign is transferred to the pole. -/
noncomputable section
namespace UV.ScalarRim
open MeasureTheory Set Real Filter Metric UV.ParityFinish
open scoped Topology

def wave (f : ℂ → ℂ) (r t : ℝ) := (UV.ParityFinish.cauchy t : ℂ) * f (circleMap 0 r (angle t))

theorem mean {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ f z)
    {M : ℝ} (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ M)
    {r : ℝ} (hr : |r|<1) :
    Integrable (wave f r) ∧ (∫ t, wave f r t) = (π:ℂ)*f 0 := by
  have hd : ∀ z∈closedBall (0:ℂ) |r|, DifferentiableAt ℂ f z := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hf z (hz.trans_lt hr)
  have hi : CircleIntegrable f 0 r :=
    ContinuousOn.circleIntegrable' (fun z hz => (hd _ (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
  have iw : Integrable (wave f r) := by
    apply (cauchy_int.mul_const M).mono'
    · have h : Continuous (fun t => circleMap 0 r (angle t)) :=
        (continuous_circleMap _ _).comp (continuous_const.mul Real.continuous_arctan)
      apply Continuous.aestronglyMeasurable
      rw [continuous_iff_continuousAt]
      intro t
      exact (Complex.continuous_ofReal.comp cauchy_cont).continuousAt.mul
        ((hf _ (by rw [norm_circleMap_zero];exact hr)).continuousAt.comp
          (f:=fun u => circleMap 0 r (angle u)) h.continuousAt)
    · filter_upwards with t
      rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cauchy_pos _)]
      exact mul_le_mul_of_nonneg_left (hb _ (by rw [norm_circleMap_zero];exact hr)) (cauchy_pos t).le
  refine ⟨iw,Complex.ext ?_ ?_⟩
  · rw [show (∫ t, wave f r t).re = ∫ t, (wave f r t).re from (integral_re iw).symm]
    simp only [wave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (circle_stereo (Complex.reCLM ∘ f) r).trans (by
      rw [Complex.reCLM.circleAverage_comp_comm hi,circleAverage_of_differentiable_on hd]; rfl)
  · rw [show (∫ t, wave f r t).im = ∫ t, (wave f r t).im from (integral_im iw).symm]
    simp only [wave,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact (circle_stereo (Complex.imCLM ∘ f) r).trans (by
      rw [Complex.imCLM.circleAverage_comp_comm hi,circleAverage_of_differentiable_on hd]; rfl)

def S (a t : ℝ) := a*(1+t^2)
def weight (a : ℝ) (g : ℝ → ℝ) (s : ℝ) := g s / (s*√(s-a))

theorem density {a : ℝ} (ha : 0<a) (g : ℝ → ℝ)
    (hi : Integrable (fun t => UV.ParityFinish.cauchy t*g (S a t))) :
    √a * (∫ s in Ioi a, weight a g s) = ∫ t,UV.ParityFinish.cauchy t*g (S a t) := by
  have hs (t) : S a (-t)=S a t := by simp [S]
  have he (t) : UV.ParityFinish.cauchy (-t)=UV.ParityFinish.cauchy t := by simp [UV.ParityFinish.cauchy]
  have h := integral_comp_neg_Ioi 0 (fun t => UV.ParityFinish.cauchy t*g (S a t))
  simp only [hs,he,neg_zero] at h
  have c := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hi
  rw [compl_Ioi,←h,←two_mul] at c
  have im : S a '' Ioi 0 = Ioi a := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact show a < a*(1+t^2) by nlinarith [mul_pos ha (sq_pos_of_pos (mem_Ioi.mp ht))]
    · intro hx
      have h0 : 0 < s/a-1 := sub_pos.mpr ((one_lt_div ha).mpr hx)
      refine ⟨_,sqrt_pos.mpr h0,?_⟩
      rw [S,sq_sqrt h0.le]
      field_simp
      ring
  have hd (t : ℝ) : HasDerivAt (S a) (a*(2*t)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_add 1).const_mul a
  have hm : MonotoneOn (S a) (Ioi 0) := fun x hx y _ hxy =>
    mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (le_of_lt hx) hxy 2) _) ha.le
  rw [←im,integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun t _ => (hd t).hasDerivWithinAt) hm,←c,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := mem_Ioi.mp ht
  dsimp only [smul_eq_mul,weight,S,UV.ParityFinish.cauchy]
  rw [show a*(1+t^2)-a=a*t^2 by ring,sqrt_mul ha.le,sqrt_sq ht'.le]
  field_simp

end UV.ScalarRim
