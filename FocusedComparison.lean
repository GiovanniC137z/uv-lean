import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Resolvent formula on the Euclidean spectral strip. The two
horizontal lines concern the dimensionless Dirac eigenvalue only.
They do not change the sector-plane pole prescription. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def band := {z : ℂ | |z.im|≤1}
def Frame (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f band ∧ ∃ C : ℝ,∀ z∈band,‖f z‖≤C

def point (x y : ℝ) : ℂ := x+y*I
def rim (x : ℝ) (s : Bool) := point x (if s then 1 else -1)
def boundary (f : ℂ → ℂ) (p x : ℝ) :=
  f (rim x false)/(rim x false-p)-f (rim x true)/(rim x true-p)

theorem point_re (x y : ℝ) : (point x y).re=x := by simp [point]
theorem point_im (x y : ℝ) : (point x y).im=y := by simp [point]

theorem rim_mem (x : ℝ) (s : Bool) : rim x s∈band := by
  cases s <;> simp [rim,band,point_im]

theorem rim_far (x : ℝ) (s : Bool) (p : ℝ) : 1≤‖rim x s-p‖ := by
  have h := abs_im_le_norm (rim x s-(p:ℂ))
  cases s <;> simpa [rim,point_im] using h

theorem no_zero (x : ℝ) (s : Bool) (p : ℝ) : rim x s-(p:ℂ)≠0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (rim_far x s p))

theorem rim_diff (x p : ℝ) :
    (rim x false-(p:ℂ))⁻¹-(rim x true-(p:ℂ))⁻¹=
      (2*I)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  have he : (rim x false-(p:ℂ))*(rim x true-(p:ℂ))=↑(1+(x-p)^2:ℝ) := by
    rw [Complex.ext_iff]
    simp only [mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,rim,point_re,point_im]
    norm_num
    <;> ring
  rw [inv_sub_inv (no_zero x false p) (no_zero x true p),he,Complex.ofReal_inv]
  rw [div_eq_mul_inv]
  congr 1
  simp [rim,point]
  <;> ring

theorem divide_rim (f : ℂ → ℂ) (p x : ℝ) :
    boundary f p x=dslope f (p:ℂ) (rim x false)-dslope f (p:ℂ) (rim x true)+
      (2*I*f p)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  rw [dslope_of_ne f (sub_ne_zero.mp (no_zero x false p)),
    dslope_of_ne f (sub_ne_zero.mp (no_zero x true p)),slope_def_field,slope_def_field,
    boundary]
  simp only [div_eq_mul_inv]
  linear_combination f p * rim_diff x p

theorem row_integral (p : ℝ) :
    Integrable (fun x : ℝ => (((1+(x-p)^2)⁻¹:ℝ):ℂ)) ∧
      (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
  have he : (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
    rw [integral_complex_ofReal,integral_sub_right_eq_self (fun y : ℝ => (1+y^2)⁻¹)]
    exact congrArg Complex.ofReal integral_univ_inv_one_add_sq
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by exact_mod_cast Real.pi_ne_zero)),he⟩

end UV.PairPlane.Diagonal

end

/-! Uniform control on the two short sides of an expanding
spectral rectangle. The divided difference fills its removable
singularity at the real eigenvalue. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def wall (f : ℂ → ℂ) (p x : ℝ) :=
  ∫ y in (-1:ℝ)..1,dslope f (p:ℂ) (point x y)

theorem band_real (p : ℝ) : band ∈ 𝓝 (p:ℂ) := by
  exact (show Continuous (fun z : ℂ => |z.im|) by fun_prop).continuousAt.eventually
    (ge_mem_nhds (by simp : |(p:ℂ).im|<1))

variable {f : ℂ → ℂ} (hf : Frame f)
include hf

theorem slide (p : ℝ) : DifferentiableOn ℂ (dslope f (p:ℂ)) band :=
  (Complex.differentiableOn_dslope (band_real p)).mpr hf.1

theorem slide_cont (p : ℝ) (s : Bool) : Continuous (fun x => dslope f (p:ℂ) (rim x s)) :=
  (slide hf p).continuousOn.comp_continuous
    (show Continuous (fun x => rim x s) by unfold rim point;fun_prop) (fun x => rim_mem x s)

omit hf in
theorem wall_bound (p : ℝ) {x C : ℝ} (hc : ∀ z∈band,‖f z‖≤C) (hx : 0 < |x-p|) :
    ‖wall f p x‖≤2*C / |x-p| * |1-(-1)| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hh : point x y∈band := by
    rw [uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
    rw [band,mem_setOf_eq,point_im]
    exact abs_le.mpr ⟨hy.1.le,hy.2⟩
  have hd : |x-p|≤‖point x y-(p:ℂ)‖ := by simpa [point_re] using
    abs_re_le_norm (point x y-(p:ℂ))
  have hp : point x y≠(p:ℂ) := sub_ne_zero.mp (norm_pos_iff.mp (hx.trans_le hd))
  rw [dslope_of_ne _ hp,slope_def_field,norm_div]
  have h0 : (p:ℂ)∈band := mem_of_mem_nhds (band_real p)
  have h := (norm_sub_le (f (point x y)) (f p)).trans ((add_le_add
    (hc _ hh) (hc _ h0)).trans_eq (two_mul C).symm)
  exact (div_le_div_of_nonneg_right h (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans h) hx hd)

theorem wall_limit (p : ℝ) {X : ℝ → ℝ} (hX : Tendsto (fun r => |X r|) atTop atTop) :
    Tendsto (fun R => wall f p (X R)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := hf.2
  have he : Tendsto (fun R => |X R-p|) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun R => |X R|+ -|p|) _
      (tendsto_atTop_add_const_right _ (-|p|) hX)
    intro R
    linarith [abs_sub_abs_le_abs_sub (X R) p]
  have hl := (tendsto_const_nhds (x:=2*C) |>.div_atTop he).mul_const |(1:ℝ)-(-1)|
  rw [zero_mul] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [he.eventually (eventually_gt_atTop 0)] with R hR
  exact wall_bound p hc hR

end UV.PairPlane.Diagonal

end

/-! Cauchy recovery on the strip, without assuming the two
individual contour terms integrable at infinity. This also covers
bounded open symbols whose values at infinity differ by direction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {f : ℂ → ℂ} (hf : Frame f)
include hf

theorem contour (p R : ℝ) :
    (∫ x in -R..R,boundary f p x)=
      I*(wall f p (-R)-wall f p R)+
      (2*I*f p)*(∫ x in -R..R,(((1+(x-p)^2)⁻¹:ℝ):ℂ)) := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope f (p:ℂ)) (point (-R) (-1)) (point R 1)
    ((slide hf p).mono (by
      intro z hz
      have h : z.im ∈ uIcc (point (-R) (-1)).im (point R 1).im := hz.2
      rw [point_im,point_im,uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at h
      exact abs_le.mpr h))
  have hd := (slide_cont hf p false).intervalIntegrable (-R) R (μ:=volume)
  have hu := (slide_cont hf p true).intervalIntegrable (-R) R (μ:=volume)
  have hb := ((row_integral p).1.const_mul (2*I*f p)).intervalIntegrable (a:= -R) (b:=R)
  simp_rw [divide_rim f p]
  rw [intervalIntegral.integral_add (hd.sub hu) hb,intervalIntegral.integral_sub hd hu,
    intervalIntegral.integral_const_mul]
  simp only [point_re,point_im,smul_eq_mul] at hr
  change (∫ x in -R..R,dslope f (p:ℂ) (rim x false)) -
    (∫ x in -R..R,dslope f (p:ℂ) (rim x true)) +
    I*wall f p R-I*wall f p (-R)=0 at hr
  linear_combination hr

theorem contour_limit (p : ℝ) :
    Tendsto (fun R => ∫ x in -R..R,boundary f p x) atTop (𝓝 (2*I*f p*Real.pi)) := by
  have hx : Tendsto (fun r : ℝ => |r|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ h => (abs_of_nonneg h).symm)
  have h₁ := wall_limit hf p (X:=fun r => -r) (by simp only [abs_neg];exact hx)
  have h₂ := wall_limit hf p (X:=fun r => r) hx
  have h₃ := intervalIntegral_tendsto_integral (row_integral p).1
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id
  rw [(row_integral p).2] at h₃
  simp_rw [contour hf p]
  simpa using ((h₁.sub h₂).const_mul I).add (h₃.const_mul (2*I*f p))

theorem contour_value (p : ℝ) (h : Integrable (boundary f p)) :
    (∫ x,boundary f p x)=2*I*f p*Real.pi :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral h
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id) (contour_limit hf p)

end UV.PairPlane.Diagonal

end

/-! Five fixed resolvents buy one integrable charged tail in dimension
four. The price on each horizontal contour is a polynomial times a
Gaussian, uniformly in the real spectral variable. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def weight (z : ℂ) := (I-z)^5*Complex.exp (-(z^2))
def costR (x : ℝ) := (10:ℝ)^5*Real.exp 1*Real.exp (-(1/2)*x^2)

theorem costR_int : Integrable costR :=
  (integrable_exp_neg_mul_sq (by norm_num : 0<(1/2:ℝ))).const_mul _

theorem costR_pos (x : ℝ) : 0 ≤ costR x := by unfold costR;positivity

theorem weight_bound (z : ℂ) (hz : z ∈ band) : ‖weight z‖≤costR z.re := by
  have hm : |z.im|≤1 := hz
  have hp : ‖I-z‖ ≤ 10*Real.exp (z.re^2/10) := by
    have hr := norm_le_abs_re_add_abs_im z
    have hh := Real.add_one_le_exp (z.re^2/10)
    apply (norm_sub_le I z).trans
    rw [norm_I]
    nlinarith [sq_nonneg (|z.re|-1),sq_abs z.re]
  have he : (-(z^2)).re≤1-z.re^2 := by
    simp only [pow_two,neg_re,mul_re]
    nlinarith [abs_le.mp hm |>.1,abs_le.mp hm |>.2]
  rw [weight,norm_mul,norm_pow,norm_exp]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 5)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,costR,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  norm_num
  <;> ring_nf

theorem weight_frame : Frame weight := by
  refine ⟨(show Differentiable ℂ weight by unfold weight;fun_prop).differentiableOn,
    10^5*Real.exp 1,?_⟩
  intro z hz
  apply (weight_bound z hz).trans
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    nlinarith [sq_nonneg z.re]))

end UV.PairPlane.Diagonal

end

/-! Exact scalar heat identity. The fixed factors enter the same
functional calculus as the moving resolvent. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem rim_cont (s : Bool) : Continuous (fun x => rim x s) := by
  unfold rim point
  fun_prop

theorem weighted_rim (s : Bool) (p : ℝ) :
    Integrable (fun x => weight (rim x s)/(rim x s-(p:ℂ))) := by
  refine costR_int.mono' ((Continuous.div
    ((show Continuous weight by unfold weight;fun_prop).comp (rim_cont s))
    ((rim_cont s).sub continuous_const) (fun x => no_zero x s p)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) (rim_far x s p)).trans
  simpa only [rim,point_re] using weight_bound _ (rim_mem x s)

theorem weighted_int (p : ℝ) : Integrable (boundary weight p) :=
  (weighted_rim false p).sub (weighted_rim true p)

theorem heat_value (p : ℝ) :
    ((I-(p:ℂ))⁻¹)^5 * (∫ x,boundary weight p x)/(2*I*Real.pi)=
      (Real.exp (-(p^2)) : ℂ) := by
  rw [contour_value weight_frame _ (weighted_int p),weight,Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow]
  have hp : I-(p:ℂ)≠0 := by simpa [rim,point] using no_zero 0 true p
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end UV.PairPlane.Diagonal

end

