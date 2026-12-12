import UV.SpinorSpectralSlope

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real
open scoped Topology ContDiff

def cell (f : ℝ → ℝ) (h z : ℝ) :=
  h/2*(f z+f (z+h)) - ∫ t in (0:ℝ)..h, f (z+t)

variable {f : ℝ → ℝ} {h z : ℝ}

theorem trapezoid (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hh : 0<h) (hz : 0<z) :
    cell f h z = 1/2 * ∫ t in (0:ℝ)..h, t*(h-t)*deriv (deriv f) (z+t) := by
  obtain ⟨h₁,hp⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf
  obtain ⟨h₂,hq⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hp
  have hm : MapsTo (fun t => z+t) (Icc 0 h) (Ioi 0) := fun t ht => add_pos_of_pos_of_nonneg hz ht.1
  have hi : IntervalIntegrable (fun t => t*(h-t)*deriv (deriv f) (z+t)) volume 0 h :=
    ((show Continuous (fun t : ℝ => t*(h-t)) by fun_prop).continuousOn.mul
      (hq.continuousOn.comp (continuous_const.add continuous_id).continuousOn hm)).intervalIntegrable_of_Icc hh.le
  have hj : IntervalIntegrable (fun t => 2*f (z+t)) volume 0 h :=
    (continuousOn_const.mul (hf.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn hm)).intervalIntegrable_of_Icc hh.le
  let P (t : ℝ) := t*(h-t)*deriv f (z+t)-(h-2*t)*f (z+t)
  have H (t : ℝ) (ht : t ∈ uIcc 0 h) :
      HasDerivAt P (t*(h-t)*deriv (deriv f) (z+t)+2*f (z+t)) t := by
    rw [uIcc_of_le hh.le] at ht
    have p := (h₁.differentiableAt (isOpen_Ioi.mem_nhds (hm ht))).hasDerivAt.comp
      (h:=fun t => z+t) t ((hasDerivAt_id' t).const_add z)
    have q := (h₂.differentiableAt (isOpen_Ioi.mem_nhds (hm ht))).hasDerivAt.comp
      (h:=fun t => z+t) t ((hasDerivAt_id' t).const_add z)
    have i := hasDerivAt_id' t
    convert ((i.mul (i.const_sub h)).mul q).sub (((i.const_mul 2).const_sub h).mul p) using 1
    simp only [Function.comp_apply,Pi.mul_apply]
    ring
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt H (hi.add hj)
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul] at E
  unfold cell
  simp only [P,add_zero] at E
  linarith

theorem parabola (h : ℝ) :
    (∫ t in (0:ℝ)..h, t*(h-t)) = h^3/6 := by
  have H (t : ℝ) (_ : t ∈ uIcc 0 h) :
      HasDerivAt (fun t => h/2*t^2-1/3*t^3) (t*(h-t)) t := by
    have d := hasDerivAt_id' t
    convert ((d.pow 2).const_mul (h/2)).sub ((d.pow 3).const_mul (1/3)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H
    ((show Continuous (fun t : ℝ => t*(h-t)) by fun_prop).intervalIntegrable _ _)]
  ring

theorem cell_limit (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hh : 0<h)
    (hs : Tendsto (fun x => x^2*deriv (deriv f) x) atTop (𝓝 (-1))) :
    Tendsto (fun z => z^2*cell f h z) atTop (𝓝 (-(h^3/12))) := by
  let F (z t : ℝ) := t*(h-t)*(z^2*deriv (deriv f) (z+t))
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  have t : Tendsto (fun z => ∫ r, F z r ∂ν) atTop (𝓝 (∫ r, -(r*(h-r)) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => r*(h-r)*2) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      have hp := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf).2
      have hq := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hp).2.continuousOn
      have hc : ContinuousOn (F z) (Ioc 0 h) :=
        (show Continuous (fun r : ℝ => r*(h-r)) by fun_prop).continuousOn.mul
          (continuousOn_const.mul (hq.comp (continuous_const.add continuous_id).continuousOn
            (fun t ht => add_pos hz ht.1)))
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · obtain ⟨A,hA⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hs) 1 one_pos)
      filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop A] with z hz ha
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀ := ht.1
      have h' := hA (z+t) (ha.trans (le_add_of_nonneg_right ht₀.le))
      rw [Real.dist_eq,abs_lt] at h'
      have h'' : |(z+t)^2*deriv (deriv f) (z+t)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hn : 0 ≤ t*(h-t) := mul_nonneg ht₀.le (sub_nonneg.mpr ht.2)
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn,abs_mul,abs_of_nonneg (sq_nonneg _)]
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h''
      apply mul_le_mul_of_nonneg_left _ hn
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le
        (le_add_of_nonneg_right ht₀.le) 2) (abs_nonneg _)).trans h''
    · exact (show Continuous (fun r : ℝ => r*(h-r)*2) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have dl := ((ratio t).pow 2).mul (hs.comp (tendsto_atTop_add_const_right _ t (tendsto_id (α:=ℝ))))
    have l := dl.const_mul (t*(h-t))
    simp only [one_pow,mul_neg_one] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    have ht₀ := ht.1
    simp only [Function.comp_apply,id_eq,F]
    field_simp
  unfold ν at t
  rw [integral_neg,← intervalIntegral.integral_of_le hh.le,parabola] at t
  have l := t.const_mul (1/2:ℝ)
  rw [show (1/2:ℝ)* -(h^3/6) = -(h^3/12) by ring] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [trapezoid hf hh hz,intervalIntegral.integral_of_le hh.le,mul_left_comm (z^2),←integral_const_mul (z^2)]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  unfold F
  ring

end UV.SpinorSpectral
