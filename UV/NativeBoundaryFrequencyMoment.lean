import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! When a positive boundary preparation varies through cosine responses, its
quadratic Taylor coefficient is controlled exactly by the second moment of
the frequencies at which the source changes the weights. -/
noncomputable section
namespace UV.PhysicalBoundary
open Real Finset Filter Set
open scoped Topology

def modeExcess (weight freq t : ℝ) := weight*(1-cos (freq*t))/8

theorem mode_excess_sinc {t : ℝ} (ht : t≠0) (weight freq : ℝ) :
    modeExcess weight freq t/t^2=(weight*freq^2/16)*sinc (freq*t/2)^2 := by
  by_cases hf : freq=0
  · simp [hf,modeExcess]
  have nz := div_ne_zero (mul_ne_zero hf ht) (by norm_num : (2:ℝ)≠0)
  have cosq : cos (freq*t)=1-2*(sin (freq*t/2))^2 := by
    conv_lhs => rw [show freq*t=(freq*t/2)+(freq*t/2) by ring,cos_add]
    nlinarith [sin_sq_add_cos_sq (freq*t/2)]
  rw [modeExcess,cosq,sinc_of_ne_zero nz]
  field_simp
  ring

theorem mode_excess_limit (weight freq : ℝ) :
    Tendsto (fun t : ℝ => modeExcess weight freq t/t^2) (𝓝[≠] 0) (𝓝 (weight*freq^2/16)) := by
  have h : Continuous (fun t : ℝ => sinc (freq*t/2)) := by fun_prop
  have wave : Tendsto (fun t : ℝ => sinc (freq*t/2)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply Tendsto.congr' (f₁:=fun t : ℝ => (weight*freq^2/16)*sinc (freq*t/2)^2) _
  · simpa using (tendsto_const_nhds (x:=weight*freq^2/16)).mul (wave.pow 2)
  · filter_upwards [self_mem_nhdsWithin] with t ht using (mode_excess_sinc ht weight freq).symm

private theorem mode_excess_nonneg {w : ℝ} (hw : 0≤w) (f t : ℝ) : 0≤modeExcess w f t :=
  div_nonneg (mul_nonneg hw (sub_nonneg.mpr (cos_le_one _))) (by norm_num)

theorem mode_excess_summable {w : ℕ → ℝ} (sw : Summable w) (hw : ∀ n,0≤w n) (f : ℕ → ℝ) (t : ℝ) :
    Summable (fun n => modeExcess (w n) (f n) t) := by
  apply sw.of_nonneg_of_le (fun n => mode_excess_nonneg (hw n) _ _) _
  intro n
  have h := mul_le_mul_of_nonneg_left (show 1-cos (f n*t)≤2 by linarith only [neg_one_le_cos (f n*t)]) (hw n)
  unfold modeExcess
  linarith [hw n]

def cosineResponse (weight freq : ℕ → ℝ) (t : ℝ) := ∑' n,modeExcess (weight n) (freq n) t

/-- A finite frequency second moment yields exactly one sixteenth of that
moment as the quadratic Taylor coefficient of this cosine comparison. -/
theorem frequency_moment_finite {w f : ℕ → ℝ} (hw : ∀ n,0≤w n) (moment : Summable (fun n => w n*(f n)^2)) :
    Tendsto (fun t : ℝ => cosineResponse w f t/t^2) (𝓝[≠] 0) (𝓝 ((∑' n,w n*(f n)^2)/16)) := by
  let a := fun n => w n*(f n)^2/16
  have bd (n) : 0≤a n := div_nonneg (mul_nonneg (hw n) (sq_nonneg _)) (by norm_num)
  have hs : Summable a := moment.div_const 16
  have h : Tendsto (fun t : ℝ => ∑' n,modeExcess (w n) (f n) t/t^2) (𝓝[≠] 0) (𝓝 (∑' n,a n)) := by
    apply tendsto_tsum_of_dominated_convergence hs (fun n => mode_excess_limit _ _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro n
    rw [mode_excess_sinc ht,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bd n) (sq_nonneg _))]
    apply mul_le_of_le_one_right (bd n)
    exact (sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _)
  simpa only [a,cosineResponse,tsum_div_const] using h

/-- Finite total mass makes the source well defined. An infinite second
moment forces its two-sided quadratic difference quotient to positive infinity. -/
theorem frequency_moment_divergent {w f : ℕ → ℝ} (sw : Summable w) (hw : ∀ n,0≤w n)
    (bad : ¬Summable (fun n => w n*(f n)^2)) :
    Tendsto (fun t : ℝ => cosineResponse w f t/t^2) (𝓝[≠] 0) atTop := by
  let a := fun n => w n*(f n)^2/16
  have an (n) : 0≤a n := div_nonneg (mul_nonneg (hw n) (sq_nonneg _)) (by norm_num)
  have div : ¬Summable a := by
    intro good
    apply bad
    simpa [a] using good.mul_right (16:ℝ)
  have sums := (not_summable_iff_tendsto_nat_atTop_of_nonneg an).mp div
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,large⟩ := (sums.eventually_gt_atTop b).exists
  have h := tendsto_finset_sum (range N) (fun n _ => mode_excess_limit (w n) (f n))
  filter_upwards [h.eventually (lt_mem_nhds large)] with t ht
  apply ht.le.trans
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right ((mode_excess_summable sw hw f t).sum_le_tsum _ (fun n _ => mode_excess_nonneg (hw n) _ _)) (sq_nonneg _)

/-- Existence of a finite quadratic coefficient is equivalent to the second
moment condition throughout this positive cosine family. -/
theorem frequency_quadratic_iff {w f : ℕ → ℝ} (sw : Summable w) (hw : ∀ n,0≤w n) :
    (∃ c : ℝ, Tendsto (fun t : ℝ => cosineResponse w f t/t^2) (𝓝[≠] 0) (𝓝 c)) ↔
      Summable (fun n => w n*(f n)^2) := by
  constructor
  · rintro ⟨c,h⟩
    by_contra bad
    exact not_tendsto_atTop_of_tendsto_nhds h (frequency_moment_divergent sw hw bad)
  · exact fun h => ⟨_,frequency_moment_finite hw h⟩

end UV.PhysicalBoundary
