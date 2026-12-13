import UV.SmoothReflection
import UV.TemporalPulse
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
namespace UV.OpenedScalar
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

def chart (a w : ℝ) := w/√(w^2+a^2)
def jac (a w : ℝ) := a^2/(√(w^2+a^2))^3
def density (a w : ℝ) := (w^2+a^2)^(-(5/2):ℝ)/(2*π)

variable {a : ℝ}

theorem chart_deriv (ha : 0<a) (w : ℝ) : HasDerivAt (chart a) (jac a w) w := by
  have hp : 0<w^2+a^2 := by positivity
  convert (hasDerivAt_id' w).div (((hasDerivAt_pow 2 w).add_const (a^2)).sqrt hp.ne')
    (sqrt_pos.mpr hp).ne' using 1
  unfold jac
  norm_num
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem chart_image (ha : 0<a) : chart a '' univ = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨w,_,rfl⟩
    change -1 < w/√(w^2+a^2) ∧ w/√(w^2+a^2) < 1
    have h : |w| < √(w^2+a^2) := by
      rw [←sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg w) (by nlinarith)
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith [le_abs_self w,neg_le_abs w]
  · rintro ⟨h₁,h₂⟩
    have hp : 0<1-y^2 := by nlinarith
    let r := a/√(1-y^2)
    have hr : 0<r := by unfold r; positivity
    have h : (y*r)^2+a^2=r^2 := by
      unfold r
      rw [mul_pow,div_pow,sq_sqrt hp.le]
      field_simp
      ring
    refine ⟨y*r,mem_univ _,?_⟩
    rw [chart,h,sqrt_sq hr.le,mul_div_cancel_right₀ _ hr.ne']

theorem substitute (ha : 0<a) (g : ℝ → ℝ) (hc : Continuous g)
    (f : ℝ → ℝ) (h : ∀ w, f w = jac a w * g (chart a w)) :
    Integrable f ∧ (∫ w, f w) = ∫ y in (-1:ℝ)..1, g y := by
  have hm : StrictMono (chart a) := strictMono_of_deriv_pos (fun w => by
    rw [(chart_deriv ha w).deriv]; unfold jac; positivity)
  have i := integrableOn_image_iff_integrableOn_abs_deriv_smul (MeasurableSet.univ (α:=ℝ))
    (fun w _ => (chart_deriv ha w).hasDerivWithinAt) hm.injective.injOn g
  have e := integral_image_eq_integral_abs_deriv_smul (MeasurableSet.univ (α:=ℝ))
    (fun w _ => (chart_deriv ha w).hasDerivWithinAt) hm.injective.injOn g
  have aux (w : ℝ) : |jac a w| • g (chart a w) = f w := by
    rw [abs_of_pos (by unfold jac; positivity),smul_eq_mul,h]
  simp only [chart_image ha,aux,integrableOn_univ,setIntegral_univ] at i e
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  exact ⟨i.mp (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self),e.symm⟩

theorem density_sqrt (ha : 0<a) (w : ℝ) :
    density a w = ((√(w^2+a^2))^5)⁻¹/(2*π) := by
  rw [density,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem zeroth (ha : 0<a) : Integrable (density a) ∧
    (∫ w, density a w) = 2/(3*π*a^4) := by
  have e := substitute ha (fun y => (1-y^2)/(2*π*a^4)) (by fun_prop) (density a) (by
    intro w
    dsimp only
    rw [density_sqrt ha,jac,chart,div_pow,sq_sqrt (by positivity)]
    field_simp
    ring_nf
    rw [sq_sqrt (by positivity)]
    ring)
  refine ⟨e.1,e.2.trans ?_⟩
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (intervalIntegrable_const) ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  norm_num
  ring

theorem second (ha : 0<a) : Integrable (fun w => density a w*w^2) ∧
    (∫ w, density a w*w^2) = 1/(3*π*a^2) := by
  have e := substitute ha (fun y => y^2/(2*π*a^2)) (by fun_prop) (fun w => density a w*w^2) (by
    intro w
    dsimp only
    rw [density_sqrt ha,jac,chart]
    field_simp)
  refine ⟨e.1,e.2.trans ?_⟩
  rw [intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

def weight (a : ℝ) := volume.withDensity (fun w => ENNReal.ofReal (density a w))

open UV.MeasuredFinish

theorem weight_data (ha : 0<a) :
    IsFiniteMeasure (weight a) ∧ Integrable (fun w : ℝ => w^2) (weight a) := by
  have hn (w : ℝ) : 0 ≤ density a w := by unfold density; positivity
  have hm : Measurable (fun w => ENNReal.ofReal (density a w)) := by unfold density; fun_prop
  haveI : IsFiniteMeasure (weight a) := by
    apply isFiniteMeasure_withDensity
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mp (zeroth ha).1.hasFiniteIntegral).ne
  have hi : Integrable (fun w : ℝ => w^2) (weight a) := by
    rw [weight,integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    exact (second ha).1
  exact ⟨inferInstance,hi⟩

theorem opened_values (ha : 0<a) :
    let h := temporalCos (weight a)
    h 0 = 2/(3*π*a^4) ∧ deriv h 0 = 0 ∧ deriv (deriv h) 0 = -(1/(3*π*a^2)) := by
  have hn (w : ℝ) : 0 ≤ density a w := by unfold density; positivity
  have hm : Measurable (fun w => ENNReal.ofReal (density a w)) := by unfold density; fun_prop
  letI := (weight_data ha).1
  have hi := (weight_data ha).2
  have h' : deriv (temporalCos (weight a)) = fun t => ∫ w, -w*sin (t*w) ∂weight a :=
    funext fun t => (temporal_derivatives _ hi t).1.deriv
  dsimp only
  rw [h',(temporal_derivatives _ hi 0).2.deriv]
  simp only [temporalCos,zero_mul,sin_zero,cos_zero,mul_one,mul_zero,integral_zero,integral_neg]
  simp only [weight,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _),smul_eq_mul,
    mul_one,(zeroth ha).2,(second ha).2,and_self]

theorem determinant_limit (ha : 0<a) :
    let h := temporalCos (weight a)
    Tendsto (fun t => (h (2*t)*h (4*t) - h (3*t)^2)/t^2) (𝓝[≠] 0)
      (𝓝 (2/(3*π*a^4)*(-(1/(3*π*a^2))))) := by
  letI := (weight_data ha).1
  have hi := (weight_data ha).2
  let h := temporalCos (weight a)
  have d (x : ℝ) : HasDerivAt h (deriv h x) x :=
    (temporal_derivatives _ hi x).1.differentiableAt.hasDerivAt
  obtain ⟨h0,h1,h2⟩ := opened_values ha
  have dd : HasDerivAt (deriv h) (-(1/(3*π*a^2))) 0 := by
    rw [← h2]
    have hd : deriv h = fun t => ∫ w, -w*sin (t*w) ∂weight a :=
      funext fun t => (temporal_derivatives _ hi t).1.deriv
    rw [hd]
    exact (temporal_derivatives _ hi 0).2.differentiableAt.hasDerivAt
  have dz (b : ℝ) : HasDerivAt (fun t => h (b*t)) 0 0 := by
    have hz : HasDerivAt h 0 (b*0) := by
      rw [mul_zero]
      have z := d 0
      change deriv h 0 = 0 at h1
      rwa [h1] at z
    simpa [Function.comp_def] using hz.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul b)
  have q := ((dz 2).sub (dz 3)).tendsto_slope_zero
  simp only [Pi.sub_apply,zero_add,mul_zero,sub_self,sub_zero,smul_eq_mul] at q
  have t := ((dz 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (pulse_limit h _ d dd)
  have v := t.sub (q.pow 2)
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at v
  change h 0 = _ at h0
  rw [h0] at v
  apply v.congr'
  filter_upwards with t
  dsimp only [pulse,h]
  ring

theorem smooth_failure (ha : 0<a) :
    let h := temporalCos (weight a)
    ∃ f : Fin 2 → ℝ → ℝ, (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      (Matrix.of fun i j => reflectionPair h (f i) (f j)).det < 0 ∧
      ¬ (Matrix.of fun i j => reflectionPair h (f i) (f j)).PosSemidef := by
  letI := (weight_data ha).1
  let h := temporalCos (weight a)
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t =>
    (temporal_derivatives _ (weight_data ha).2 t).1.continuousAt
  have ht := (determinant_limit ha).mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨t,hn,hp⟩ := ((ht.eventually (gt_mem_nhds (by
    exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr (by positivity))))).and
    self_mem_nhdsWithin).exists
  have ht' : 0<t := hp
  have neg : h (t+t) * h (2*t+2*t) - h (t+2*t)*h (2*t+t) < 0 := by
    have q := (div_lt_iff₀ (by positivity : 0<t^2)).mp hn
    rw [zero_mul] at q
    convert q using 1
    unfold h
    ring_nf
  obtain ⟨f,hf,_,hd,hnp⟩ := smooth_counterexample_of_negative_point_determinant hc ht' (by positivity) neg
  exact ⟨f,hf,hd,hnp⟩
end UV.OpenedScalar
