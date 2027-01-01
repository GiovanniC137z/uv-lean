import UV.LateFinishExcursion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Mixed chord on the pinned unit interval. Rescale physical duration
T to 1, keeping the heat generator's factor 2 in the covariance. -/
noncomputable section
namespace UV.ExcChord
open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal

abbrev time := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure time where
  measure_univ := by simp [time]

theorem chord_average (F : ℝ → ℝ) (hF : Continuous F) (sym : ∀ t, F (1-t) = F t)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, F |u-v| ∂time) = ∫ t, F t ∂time := by
  unfold time
  rw [←intervalIntegral.integral_of_le zero_le_one,
    ←intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous (fun v => F |u-v|) := by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
    (hc.intervalIntegrable u 1),←intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 u) (hF.intervalIntegrable u 1)]
  congr 1
  · have e := intervalIntegral.integral_comp_sub_left (a:=0) (b:=u) F u
    rw [sub_self,sub_zero] at e
    refine Eq.trans ?_ e
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.1.le] at ht
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  · have e := intervalIntegral.integral_comp_sub_left (a:=u) (b:=1) F (1+u)
    rw [add_sub_cancel_right,add_sub_cancel_left] at e
    refine Eq.trans ?_ e
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu.2] at ht
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1),show 1+u-t=1-(-(u-t)) by ring,sym]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cos_of_bridge {D : Ω → ℝ} {V : ℝ} (hm : Measurable D) (hv : 0 ≤ V)
    (hd : μ.map D = gaussianReal 0 V.toNNReal) (ω : ℝ) :
    (∫ w, cos (ω * D w) ∂μ) = exp (-(V*ω^2)/2) := by
  have h := charFun_gaussianReal (μ:=0) (v:=V.toNNReal) ω
  rw [←hd,charFun_apply_real,integral_map hm.aemeasurable (by fun_prop)] at h
  have hi : Integrable (fun w => Complex.exp ((ω:ℂ)*↑(D w)*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with w
    rw [←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have e := integral_re hi
  rw [h] at e
  have eq : (ω:ℂ) * (↑(0:ℝ)) * Complex.I - (↑V.toNNReal:ℂ) * (ω:ℂ)^2 / 2 =
      (↑(-(V*ω^2)/2:ℝ):ℂ) := by
    push_cast
    rw [coe_toNNReal _ hv]
    ring
  rw [eq,←Complex.ofReal_exp] at e
  simpa only [←Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re, RCLike.re_to_complex] using e

def chord (T X t : ℝ) := exp (-T*X*t*(1-t))

def phase (ω : ℝ) (b : Ω → ℝ → ℝ) (w : Ω) (u v : ℝ) :=
  cos (ω*(b w u - b w v))

theorem swap (f : Ω → ℝ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℝ × ℝ) => f p.1 p.2.1 p.2.2))
    (hb : ∀ w u v, |f w u v| ≤ 1) :
    (∫ w, ∫ u, ∫ v, f w u v ∂time ∂time ∂μ) =
      ∫ u, ∫ v, ∫ w, f w u v ∂μ ∂time ∂time := by
  let g (w : Ω) (p : ℝ × ℝ) := f w p.1 p.2
  have hi : Integrable (Function.uncurry g) (μ.prod (time.prod time)) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with p
    exact hb p.1 p.2.1 p.2.2
  trans ∫ w, ∫ p, g w p ∂time.prod time ∂μ
  · apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with w hw
    exact (integral_prod (g w) hw).symm
  rw [integral_integral_swap hi]
  exact integral_prod _ hi.integral_prod_right

theorem eval_inc {b : Ω → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    {T : ℝ} (ht : 0<T) {u v : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (hd : μ.map (fun w => b w u - b w v) =
        gaussianReal 0 (2*T*|u-v| *(1-|u-v|)).toNNReal) (ω : ℝ) :
    (∫ w, phase ω b w u v ∂μ) = chord T (ω^2) |u-v| := by
  have hvv : 0 ≤ 1-|u-v| := sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩)
  have hD : Measurable (fun w => b w u - b w v) :=
    (hb.comp (measurable_id.prodMk (measurable_const (a:=u)))).sub
      (hb.comp (measurable_id.prodMk (measurable_const (a:=v))))
  unfold phase chord
  rw [cos_of_bridge hD (by positivity : 0 ≤ 2*T*|u-v| *(1-|u-v|)) hd ω]
  congr 1
  ring

theorem phase_integral {b : Ω → ℝ → ℝ} (hb : Measurable (Function.uncurry b))
    {T : ℝ} (ht : 0<T)
    (hd : ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Ioc (0:ℝ) 1,
      μ.map (fun w => b w u - b w v) =
        gaussianReal 0 (2*T*|u-v| *(1-|u-v|)).toNNReal) (ω : ℝ) :
    (∫ w, ∫ u, ∫ v, phase ω b w u v ∂time ∂time ∂μ) =
      ∫ t in (0:ℝ)..1, chord T (ω^2) t := by
  have hm : Measurable (fun p : Ω × (ℝ × ℝ) => phase ω b p.1 p.2.1 p.2.2) := by
    have m₁ : Measurable (fun p : Ω × (ℝ × ℝ) => b p.1 p.2.1) :=
      hb.comp (measurable_fst.prodMk measurable_snd.fst)
    have m₂ : Measurable (fun p : Ω × (ℝ × ℝ) => b p.1 p.2.2) :=
      hb.comp (measurable_fst.prodMk measurable_snd.snd)
    exact (measurable_const.mul (m₁.sub m₂)).cos
  rw [swap (μ:=μ) (phase ω b) hm (fun _ _ _ => abs_cos_le_one _),
    intervalIntegral.integral_of_le zero_le_one]
  have ha : ∀ᵐ u ∂time, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  trans ∫ _u, (∫ t, chord T (ω^2) t ∂time) ∂time
  · apply integral_congr_ae
    filter_upwards [ha] with u hu
    have hc := chord_average (chord T (ω^2)) (by unfold chord; fun_prop) (by
      intro t
      unfold chord
      congr 1
      ring) hu
    refine Eq.trans ?_ hc
    apply integral_congr_ae
    filter_upwards [ha] with v hv using eval_inc hb ht hu hv (hd u hu v hv) ω
  · simp [time]

end UV.ExcChord
