import UV.ParityAnalyticCircle

/-! A bounded imaginary part has its full Poisson representation
above every positive horizontal line. No existence of a real-axis
boundary value is used here. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def InStrip (F : ℂ → ℂ) (C : ℝ) := ∀ z : ℂ,0<z.im → |(F z).im|≤C
variable {F : ℂ → ℂ} {C : ℝ} (hf : UpperAnalytic F) (hb : InStrip F C)

theorem cauchy_pos (t : ℝ) : 0<cauchy t := by unfold cauchy;positivity

theorem cauchy_cont : Continuous cauchy := by
  have hz (t : ℝ) : 1+t^2≠0 := by positivity
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ hz

theorem cauchy_int : Integrable cauchy := integrable_inv_one_add_sq
theorem cauchy_mass : (∫ t,cauchy t)=Real.pi := integral_univ_inv_one_add_sq

theorem cauchy_mul {x : ℝ} (h : |x|≤C) (t : ℝ) : ‖cauchy t*x‖ ≤ cauchy t*C := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (cauchy_pos t)]
  exact mul_le_mul_of_nonneg_left h (cauchy_pos t).le

include hf in
theorem horizontal_cont {y : ℝ} (hy : 0<y) : Continuous (fun x => AtHeight F x y) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl := hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)
  exact Complex.continuous_im.continuousAt.comp (hl.continuousAt.comp (f:=fun v : ℝ => (v:ℂ)+y*I)
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const))

include hb in
theorem horizontal_bound {y : ℝ} (hy : 0<y) (x : ℝ) : |AtHeight F x y|≤C :=
  hb ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)

include hf in
theorem disk_limit (x : ℝ) {y a : ℝ} (ha : 0<a) (t : ℝ) :
    Tendsto (fun r => (F (liftPoint x y a (circleMap 0 r (angle t)))).im)
      (𝓝[<] (1:ℝ)) (𝓝 (AtHeight F (x+y*t) a)) := by
  have hw : 0<(liftPoint x y a (circleMap 0 1 (angle t))).im := by
    rw [lift_circle]
    simpa using ha
  have h : ContinuousAt (liftPoint x y a) (circleMap 0 1 (angle t)) :=
    continuousAt_const.add ((cay_diff (circle_away t)).continuousAt.const_mul _)
  have ht : Continuous (fun r => circleMap 0 r (angle t)) := by unfold circleMap;fun_prop
  have hl := Complex.continuous_im.continuousAt.comp
    ((hf _ hw).continuousAt.comp (f:=fun r => liftPoint x y a (circleMap 0 r (angle t)))
      (h.comp (f:=fun r => circleMap 0 r (angle t)) (ht.continuousAt (x:=1))))
  simpa only [Function.comp_def,lift_circle,AtHeight] using
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))

include hf hb in
theorem line_poisson {y a : ℝ} (x : ℝ) (hy : 0<y) (ha : 0<a) :
    (∫ t,cauchy t * AtHeight F (x+y*t) a)=Real.pi*AtHeight F x (y+a) := by
  let M := fun r t => cauchy t*(F (liftPoint x y a (circleMap 0 r (angle t)))).im
  have hR : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),|r|<1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ r in 𝓝[<] (1:ℝ),-1<r from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1:ℝ)<1)))] with r hr hl
    exact abs_lt.mpr ⟨hl,hr⟩
  have hz {r : ℝ} (hr : |r|<1) (t : ℝ) : ‖circleMap 0 r (angle t)‖<1 := by
    rw [norm_circleMap_zero];exact hr
  have hm : ∀ᶠ r in 𝓝[<] (1:ℝ),AEStronglyMeasurable (M r) volume := by
    filter_upwards [hR] with r hr
    have hc : Continuous (fun t => circleMap 0 r (angle t)) :=
      (continuous_circleMap _ _).comp (continuous_const.mul Real.continuous_arctan)
    apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro t
    exact cauchy_cont.continuousAt.mul (Complex.continuous_im.continuousAt.comp
      ((upper_comp hf x hy ha (hz hr t)).continuousAt.comp (f:=fun u => circleMap 0 r (angle u)) hc.continuousAt))
  have ht : Tendsto (fun r => ∫ t,M r t) (𝓝[<] (1:ℝ))
      (𝓝 (∫ t,cauchy t * AtHeight F (x+y*t) a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*C)
      hm ?_ (cauchy_int.mul_const C) ?_
    · filter_upwards [hR] with r hr
      exact .of_forall fun t => cauchy_mul (hb _ (lifted_above x hy ha (hz hr t))) _
    exact .of_forall fun t => tendsto_const_nhds.mul (disk_limit hf x ha t)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (hR.mono fun _ hr => (disk_mean hf x hy ha hr).symm))

end UV.ParityFinish
