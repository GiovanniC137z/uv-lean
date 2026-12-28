import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import UV.CliffordWard
import Mathlib.Analysis.CStarAlgebra.Matrix
import UV.ContinueNormalPhotonEnvelope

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
    ring
  rw [inv_sub_inv (no_zero x false p) (no_zero x true p),he,Complex.ofReal_inv]
  rw [div_eq_mul_inv]
  congr 1
  simp [rim,point]
  ring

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
  have hd : |x-p|≤‖point x y-(p:ℂ)‖ := by
    simpa [point_re] using abs_re_le_norm (point x y-(p:ℂ))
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
  ring_nf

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

/-! Real Euclidean slash in the fixed Hermitian representation.
The pole used here is a nonreal spectral parameter of the Euclidean
Dirac matrix, independent of the vectorial physical prescription. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
abbrev Momentum := DiracMomentum
abbrev Spin := DiracMatrix
abbrev Line := ℝ × Bool
def param (z : Line) := rim z.1 z.2
def fixed : Line := (0,true)
def gap (z : Line) (p : Momentum) : Spin := param z • (1 : Spin)-diracSlash p
def numerator (z : Line) (p : Momentum) : Spin := param z • (1 : Spin)+diracSlash p
def denom (z : Line) (p : Momentum) : ℂ :=
  (param z-(‖p‖:ℂ))*(param z-↑(-‖p‖:ℝ))
def kernel (z : Line) (p : Momentum) := (denom z p)⁻¹ • numerator z p

theorem slash_star (p : Momentum) : star (diracSlash p)=diracSlash p := by
  rw [diracSlash,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul,Complex.star_def,Complex.conj_ofReal]
  exact congrArg (fun A => ((p i:ℝ):ℂ) • A) (euclideanGamma_isHermitian i)

theorem slash_norm (p : Momentum) : ‖diracSlash p‖=‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,← CStarRing.norm_star_mul_self,slash_star,diracSlash_sq,norm_smul,
    norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]

theorem slash_cont : Continuous diracSlash := by
  unfold diracSlash
  fun_prop

theorem denom_ne (z : Line) (p : Momentum) : denom z p≠0 :=
  mul_ne_zero (no_zero _ _ _) (no_zero _ _ _)

theorem gap_kernel (z : Line) (p : Momentum) : gap z p*kernel z p=1 := by
  rw [kernel,mul_smul_comm]
  have h : gap z p*numerator z p=denom z p • (1 : Spin) := by
    rw [gap,numerator,sub_mul,mul_add,mul_add,diracSlash_sq]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
    have he : denom z p=param z*param z-↑(‖p‖^2:ℝ) := by
      rw [denom,Complex.ofReal_neg,Complex.ofReal_pow]
      ring
    rw [he,sub_smul]
    abel
  rw [h,inv_smul_smul₀ (denom_ne z p)]

theorem kernel_gap (z : Line) (p : Momentum) : kernel z p*gap z p=1 := by
  rw [kernel,smul_mul_assoc]
  have h : numerator z p*gap z p=denom z p • (1 : Spin) := by
    rw [gap,numerator,add_mul,mul_sub,mul_sub,diracSlash_sq]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
    have he : denom z p=param z*param z-↑(‖p‖^2:ℝ) := by
      rw [denom,Complex.ofReal_neg,Complex.ofReal_pow]
      ring
    rw [he,sub_smul]
    abel
  rw [h,inv_smul_smul₀ (denom_ne z p)]

theorem kernel_shift (z : Line) (p q : Momentum) :
    kernel z (p+q)-kernel z p=kernel z (p+q)*diracSlash q*kernel z p := by
  have he : diracSlash q=gap z p-gap z (p+q) := by
    rw [gap,gap,diracSlash_add]
    abel
  rw [he,mul_sub,sub_mul,kernel_gap,mul_assoc,gap_kernel,mul_one,one_mul]

theorem kernel_cont (s : Bool) : Continuous (fun a : ℝ × Momentum => kernel (a.1,s) a.2) := by
  have hd : Continuous (fun a : ℝ × Momentum => denom (a.1,s) a.2) := by
    cases s <;> simp [denom,param,rim,point] <;> fun_prop
  have hn : Continuous (fun a : ℝ × Momentum => numerator (a.1,s) a.2) := by
    have hm : Continuous (fun a : ℝ × Momentum => param (a.1,s)) := by
      cases s <;> simp [param,rim,point] <;> fun_prop
    exact (hm.smul continuous_const).add (slash_cont.comp continuous_snd)
  exact (hd.inv₀ (fun _ => denom_ne _ _)).smul hn

theorem kernel_at (z : Line) : Continuous (kernel z) :=
  by
    have h := (kernel_cont z.2).comp (show Continuous (fun k : Momentum => (z.1,k)) by fun_prop)
    simpa only [Function.comp_def] using h

theorem real_spin (r : ℝ) (A : Spin) : (r:ℂ) • A=r • A := by
  ext i j
  simp [Complex.real_smul]

end UV.PairPlane.Diagonal

end

/-! A Cauchy envelope that also integrates in the open spectral
parameter after any one mark. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator

def ray (x : ℝ) := (Real.sqrt (1+x^2))⁻¹
def envelope (x : ℝ) (k : Momentum) := ray (x-‖k‖)+ray (x- -‖k‖)

theorem ray_pos (x : ℝ) : 0<ray x := by unfold ray;positivity
theorem ray_sq (x : ℝ) : (ray x)^2=(1+x^2)⁻¹ := by
  rw [ray,inv_pow,Real.sq_sqrt (by positivity)]

theorem ray_le (x : ℝ) : ray x ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [ray_sq,one_pow]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem rim_abs (x p : ℝ) (s : Bool) :
    ‖rim x s-(p:ℂ)‖⁻¹=ray (x-p) := by
  have he : ‖rim x s-(p:ℂ)‖^2=1+(x-p)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [sub_re,sub_im,ofReal_im,ofReal_re,rim,point_im,point_re]
    cases s <;> norm_num <;> ring
  rw [ray,← he,Real.sqrt_sq (norm_nonneg _)]

theorem charge_triangle (z n : ℂ) :
    ‖z‖ + ‖n‖ ≤ ‖z-n‖+‖z+n‖ := by
  have h₁ := norm_add_le (z-n) (z+n)
  have h₂ := norm_sub_le (z+n) (z-n)
  rw [show z-n+(z+n)=2*z by ring,norm_mul,Complex.norm_ofNat] at h₁
  rw [show z+n-(z-n)=2*n by ring,norm_mul,Complex.norm_ofNat] at h₂
  linarith

theorem kernel_bound (z : Line) (p : Momentum) : ‖kernel z p‖≤envelope z.1 p := by
  let a := param z-(‖p‖:ℂ)
  let b := param z-↑(-‖p‖:ℝ)
  have ha : 0<‖a‖ := norm_pos_iff.mpr (no_zero _ _ _)
  have hb : 0<‖b‖ := norm_pos_iff.mpr (no_zero _ _ _)
  have hn : ‖numerator z p‖≤‖a‖+‖b‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_one,mul_one,slash_norm]
    simpa [a,b,Complex.norm_real,sub_neg_eq_add] using charge_triangle (param z) (‖p‖:ℂ)
  rw [kernel,norm_smul,norm_inv,denom,norm_mul,envelope,
    ← rim_abs _ _ z.2,← rim_abs _ _ z.2]
  change (‖a‖*‖b‖)⁻¹*‖numerator z p‖ ≤ ‖a‖⁻¹+‖b‖⁻¹
  rw [inv_mul_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem kernel_two (z : Line) (p : Momentum) : ‖kernel z p‖≤2 :=
  (kernel_bound z p).trans ((add_le_add (ray_le _) (ray_le _)).trans_eq (by norm_num))

theorem fixed_bound (p : Momentum) : ‖kernel fixed p‖≤2*ray ‖p‖ := by
  apply (kernel_bound _ _).trans
  simp [fixed,envelope,ray,two_mul]

end UV.PairPlane.Diagonal

end

/-! Products and finite sums of shifted resolvents. The grade counts
the five distinguished poles, independently of the number of
insertions. All momenta, directions, and spectral variables can vary
continuously in an arbitrary parameter space. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X : Type} [TopologicalSpace X]
abbrev Symbol (X : Type) := X → Momentum → Spin

def drag (q : X → Momentum) (F : Symbol X) : Symbol X :=
  fun x k => F x (k+q x)

inductive Word (X : Type) [TopologicalSpace X] : ℕ → Symbol X → Prop where
  | vanish (n) : Word X n (fun _ _ => 0)
  | id : Word X 0 (fun _ _ => 1)
  | spin {u : X → Momentum} (hu : Continuous u) (hb : ∀ x,‖u x‖≤1) :
      Word X 0 (fun x _ => diracSlash (u x))
  | pole {z : X → ℝ} (s : Bool) (hz : Continuous z)
      {p : X → Momentum} (hp : Continuous p) :
      Word X 0 (fun x k => kernel (z x,s) (k+p x))
  | anchor {p : X → Momentum} (hp : Continuous p) :
      Word X 1 (fun x k => kernel fixed (k+p x))
  | neg {n F} (hf : Word X n F) : Word X n (fun x k => -F x k)
  | add {n F G} (hf : Word X n F) (hg : Word X n G) :
      Word X n (fun x k => F x k + G x k)
  | mul {n m F G} (hf : Word X n F) (hg : Word X m G) :
      Word X (n+m) (fun x k => F x k * G x k)

variable {n : ℕ} {F : Symbol X}

theorem smooth (h : Word X n F) : Continuous (Function.uncurry F) := by
  induction h with
  | vanish | id => exact continuous_const
  | spin hu _ => exact (slash_cont.comp hu).comp continuous_fst
  | @pole z s hz p hp =>
    have h := (kernel_cont s).comp (show Continuous
      (fun a : X × Momentum => (z a.1,a.2+p a.1)) by fun_prop)
    simpa only [Function.comp_def,Function.uncurry] using h
  | @anchor p hp =>
    have h := (kernel_at fixed).comp (show Continuous
      (fun a : X × Momentum => a.2+p a.1) by fun_prop)
    simpa only [Function.comp_def,Function.uncurry] using h
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem shift {q : X → Momentum} (hq : Continuous q) (h : Word X n F) :
    Word X n (drag q F) := by
  induction h with
  | vanish => exact .vanish _
  | id => exact .id
  | spin hu hb => exact .spin hu hb
  | pole s hz hp => unfold drag;simpa only [add_assoc] using Word.pole s hz (hq.add hp)
  | anchor hp => unfold drag;simpa only [add_assoc] using Word.anchor (hq.add hp)
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem word_sum {ι : Type} (S : Finset ι) {f : ι → Symbol X}
    (hf : ∀ i∈S,Word X n (f i)) : Word X n (fun x k => ∑ i∈S,f i x k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Word.vanish (X:=X) n)
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end UV.PairPlane.Diagonal

end

/-! A finite transfer is factored exactly, even at zero length,
with a continuous extension in its chosen direction. Each
resolvent is varied, including every distinguished factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X : Type} [TopologicalSpace X] {n : ℕ} {F : Symbol X}

theorem take_mark {r : X → ℝ} {v : X → Momentum}
    (hr : Continuous r) (hv : Continuous v) (hn : ∀ x,‖v x‖≤1)
    (h : Word X n F) :
    ∃ G, Word X n G ∧ ∀ x k, F x (k+r x • v x)-F x k=r x • G x k := by
  let q := fun x => r x • v x
  have hq : Continuous q := hr.smul hv
  have hs := Word.spin hv hn
  induction h with
  | vanish n => exact ⟨_,.vanish n,by simp⟩
  | id => exact ⟨_,.vanish 0,by simp⟩
  | spin => exact ⟨_,.vanish 0,by simp⟩
  | @pole z s hz p hp =>
    refine ⟨_, ((Word.pole s hz (hq.add hp)).mul hs).mul (Word.pole s hz hp),?_⟩
    intro x k
    dsimp only
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,real_spin]
    rw [add_assoc,add_comm (p x)]
  | @anchor p hp =>
    refine ⟨_, ((Word.pole (z:=fun _ : X => 0) true continuous_const
      (hq.add hp)).mul hs).mul (Word.anchor hp),?_⟩
    intro x k
    dsimp only
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,real_spin]
    rw [add_assoc,add_comm (p x)]
  | neg _ i =>
    obtain ⟨A,hA,eA⟩ := i
    refine ⟨_,hA.neg,?_⟩
    intro x k
    dsimp only
    rw [smul_neg,← eA,neg_sub_neg,neg_sub]
  | add _ _ i j =>
    obtain ⟨A,hA,eA⟩ := i
    obtain ⟨B,hB,eB⟩ := j
    refine ⟨_,hA.add hB,?_⟩
    intro x k
    rw [add_sub_add_comm,eA,eB,smul_add]
  | @mul a b A B hA hB i j =>
    obtain ⟨C,hC,eC⟩ := i
    obtain ⟨D,hD,eD⟩ := j
    refine ⟨_,((shift hq hA).mul hD).add (hC.mul hB),?_⟩
    intro x k
    rw [smul_add,← mul_smul_comm,← smul_mul_assoc,← eD,← eC]
    simp only [drag,q,mul_sub,sub_mul]
    abel

end UV.PairPlane.Diagonal

end

/-! Each word is bounded by one of finitely many translates. The
choice of center can depend on all momenta. In particular it is
unnecessary to assume bounded internal photon transfers. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
open ContinuousMap
variable {X : Type} [TopologicalSpace X] {n m : ℕ} {F G : Symbol X}

def BoundedWord (n : ℕ) (F : Symbol X) : Prop :=
  ∃ B : ℝ, 0≤B ∧ ∃ S : Finset C(X,Momentum), ∀ x k, ∃ p∈S,
    ‖F x k‖≤ B*normalPhotonWeight n (k+p x)

theorem weight_mono {u v : Momentum} (h : ‖u‖ ≤ ‖v‖) (n : ℕ) :
    normalPhotonWeight n v ≤ normalPhotonWeight n u := by
  unfold normalPhotonWeight
  gcongr

theorem bound_one {B : ℝ} (hb : 0 ≤ B) (p : C(X,Momentum))
    (hf : ∀ x k,‖F x k‖≤B*normalPhotonWeight n (k+p x)) : BoundedWord n F :=
  ⟨B,hb,{p},fun x k => ⟨p,Finset.mem_singleton_self _,hf x k⟩⟩

theorem fixed_decay (k : Momentum) :
    ‖kernel fixed k‖≤4*normalPhotonWeight 1 k := by
  apply (fixed_bound k).trans
  unfold ray normalPhotonWeight
  rw [pow_one,← div_eq_mul_inv,← div_eq_mul_inv]
  have h : 1+‖k‖≤2*Real.sqrt (1+‖k‖^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (1-‖k‖)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem bound_add (hf : BoundedWord n F) (hg : BoundedWord n G) :
    BoundedWord n (fun x k => F x k+G x k) := by
  classical
  obtain ⟨A,ha,S,hs⟩ := hf
  obtain ⟨B,hb,T,ht⟩ := hg
  refine ⟨A+B,add_nonneg ha hb,S∪T,fun x k => ?_⟩
  obtain ⟨p,hp,h⟩ := hs x k
  obtain ⟨q,hq,g⟩ := ht x k
  rcases le_total ‖k+p x‖ ‖k+q x‖ with d|d
  · refine ⟨p,Finset.mem_union_left _ hp,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h (g.trans
      (mul_le_mul_of_nonneg_left (weight_mono d n) hb)))
  · refine ⟨q,Finset.mem_union_right _ hq,?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.trans
      (mul_le_mul_of_nonneg_left (weight_mono d n) ha)) g)

theorem weight_mul (u : Momentum) (a b : ℕ) :
    normalPhotonWeight (a+b) u=normalPhotonWeight a u*normalPhotonWeight b u := by
  simp only [normalPhotonWeight,pow_add,mul_inv]

theorem bound_mul (hf : BoundedWord n F) (hg : BoundedWord m G) :
    BoundedWord (n+m) (fun x k => F x k*G x k) := by
  classical
  obtain ⟨A,ha,S,hs⟩ := hf
  obtain ⟨B,hb,T,ht⟩ := hg
  refine ⟨A*B,mul_nonneg ha hb,S∪T,fun x k => ?_⟩
  obtain ⟨p,hp,h⟩ := hs x k
  obtain ⟨q,hq,g⟩ := ht x k
  rcases le_total ‖k+p x‖ ‖k+q x‖ with d|d
  · refine ⟨p,Finset.mem_union_left _ hp,?_⟩
    rw [weight_mul,mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul h
      (g.trans (mul_le_mul_of_nonneg_left (weight_mono d m) hb))
      (norm_nonneg _) ((norm_nonneg _).trans h))
  · refine ⟨q,Finset.mem_union_right _ hq,?_⟩
    rw [weight_mul,mul_mul_mul_comm]
    have h' := h.trans (mul_le_mul_of_nonneg_left (weight_mono d n) ha)
    exact (norm_mul_le _ _).trans (mul_le_mul h' g (norm_nonneg _) ((norm_nonneg _).trans h'))

theorem word_bound (h : Word X n F) : BoundedWord n F := by
  induction h with
  | vanish => exact bound_one (B:=0) le_rfl 0 (by simp)
  | id => exact bound_one (B:=1) zero_le_one 0 (by simp [normalPhotonWeight])
  | spin _ hu =>
    exact bound_one (B:=1) zero_le_one 0 (by
      intro x k
      simpa [normalPhotonWeight,slash_norm] using hu x)
  | @pole z s hz p hp =>
    exact bound_one (B:=2) (by norm_num) ⟨_,hp⟩ (by
      intro x k
      simpa [normalPhotonWeight] using kernel_two (z x,s) (k+p x)
      )
  | anchor hp => exact bound_one (B:=4) (by norm_num) ⟨_,hp⟩ fun _ _ => fixed_decay _
  | neg _ i =>
    obtain ⟨A,ha,S,hs⟩ := i
    exact ⟨A,ha,S,by simpa only [norm_neg] using hs⟩
  | add _ _ i j => exact bound_add i j
  | mul _ _ i j => exact bound_mul i j

end UV.PairPlane.Diagonal

end

/-! The charged loop integral is absolutely convergent with a uniform
bound on its full norm integral. A local envelope gives actual
continuity through exceptional momenta, with directions retained. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X : Type} [TopologicalSpace X] {F : Symbol X}

def tail (k : Momentum) := normalPhotonWeight 5 k

theorem tail_int : Integrable tail :=
  normal_photon_weight_integrable volume (by rw [finrank_euclideanSpace_fin];decide)
theorem tail_pos (k : Momentum) : 0≤tail k := by
  unfold tail normalPhotonWeight
  positivity

theorem joint_cont (h : Word X 5 F) (x : X) : Continuous (F x) :=
  (smooth h).comp (show Continuous (fun k : Momentum => (x,k)) by fun_prop)

theorem uniform_word (h : Word X 5 F) :
    ∃ B : ℝ,0≤B ∧ ∀ x,Integrable (F x) ∧ (∫ k,‖F x k‖) ≤ B := by
  obtain ⟨A,ha,S,hs⟩ := word_bound h
  refine ⟨∑ _p∈S,A*(∫ k,tail k), Finset.sum_nonneg (fun _ _ =>
    mul_nonneg ha (integral_nonneg tail_pos)),fun x => ?_⟩
  let f := fun (p : C(X,Momentum)) (k : Momentum) => A*tail (k+p x)
  have hi (p) : Integrable (f p) := (tail_int.comp_add_right (p x)).const_mul _
  have hm (k) : ‖F x k‖ ≤ ∑ p∈S,f p k := by
    obtain ⟨p,hp,g⟩ := hs x k
    exact g.trans (Finset.single_le_sum (f:=fun p => f p k)
      (fun i _ => mul_nonneg ha (tail_pos _)) hp)
  have hsum := integrable_finset_sum S fun p _ => hi p
  have hint := hsum.mono' (joint_cont h x).aestronglyMeasurable (ae_of_all _ hm)
  refine ⟨hint,(integral_mono hint.norm hsum hm).trans_eq ?_⟩
  rw [integral_finset_sum S (fun p _ => hi p)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [show f p=fun k => A*tail (k+p x) by rfl,integral_const_mul,integral_add_right_eq_self]

theorem word_int (h : Word X 5 F) (x : X) : Integrable (F x) := by
  obtain ⟨_,_,u⟩ := uniform_word h
  exact (u x).1

theorem local_word (h : Word X 5 F) (y : X) :
    ∃ M : ℝ,∀ᶠ x in 𝓝 y,∀ k,‖F x k‖≤M*tail k := by
  obtain ⟨A,ha,S,hs⟩ := word_bound h
  let f := fun x => ∑ p∈S,A*(1+‖p x‖)^5
  have hc : Continuous f := by
    unfold f
    exact continuous_finset_sum _ fun p _ => by fun_prop
  refine ⟨f y+1,?_⟩
  filter_upwards [hc.continuousAt.eventually (ge_mem_nhds
    (show f y<f y+1 by linarith))] with x hx k
  obtain ⟨p,hp,g⟩ := hs x k
  have hh := normal_photon_weight_cell (norm_nonneg (p x)) (k+p x) (-p x) (le_of_eq (norm_neg _)) 5
  rw [add_neg_cancel_right] at hh
  apply (g.trans (mul_le_mul_of_nonneg_left hh ha)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tail_pos k)
  exact (Finset.single_le_sum (f:=fun p : C(X,Momentum) => A*(1+‖p x‖)^5)
    (fun _ _ => by positivity) hp).trans hx

theorem word_cont [FirstCountableTopology X] (h : Word X 5 F) :
    Continuous (fun x => ∫ k,F x k) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M,hm⟩ := local_word h x
  refine continuousAt_of_dominated (Eventually.of_forall fun y =>
    (word_int h y).aestronglyMeasurable) (hm.mono fun y h' => ae_of_all _ h')
    (tail_int.const_mul M) (ae_of_all _ fun k => ?_)
  exact ((smooth h).comp (show Continuous (fun y : X => (y,k)) by fun_prop)).continuousAt

end UV.PairPlane.Diagonal

end

/-! S is a set of distinct source labels, not a set of momenta.
Labels can carry equal momenta. The recursion is the coefficient
equation after multiplying on the left by the first Dirac factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι]
def chooseLine (z : Line) (c : Bool) := if c then fixed else z
def grade : List Bool → ℕ
  | [] => 0
  | c::cs => (if c then 1 else 0)+grade cs

def packet : List Bool := [false,true,true,true,true,true]
theorem packet_grade : grade packet=5 := by decide

def walk (M : Finset ι) (q : ι → Momentum) (i : ι) (f : Momentum → Spin) (k : Momentum) :=
  if i∈M then f (k+q i)-f k else f (k+q i)

def jet (z : Line) (u q : ι → Momentum) (M : Finset ι) :
    List Bool → Finset ι → Momentum → Spin
  | [], S, _ => if S=∅ then 1 else 0
  | c::cs,S,k => kernel (chooseLine z c) k *
    (jet z u q M cs S k + ∑ i∈S.attach, diracSlash (u i.val) *
      walk M q i.val (jet z u q M (c::cs) (S.erase i.val)) k)
termination_by cs S _ => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

theorem jet_cons (z : Line) (u q : ι → Momentum) (M : Finset ι)
    (c : Bool) (cs : List Bool) (S : Finset ι) (k : Momentum) :
    jet z u q M (c::cs) S k = kernel (chooseLine z c) k *
      (jet z u q M cs S k + ∑ i∈S, diracSlash (u i) *
        walk M q i (jet z u q M (c::cs) (S.erase i)) k) := by
  rw [jet]
  congr 2
  exact Finset.sum_attach S (fun i => diracSlash (u i) *
    walk M q i (jet z u q M (c::cs) (S.erase i)) k)

theorem step (z : Line) (u q : ι → Momentum) (M : Finset ι)
    (c : Bool) (cs : List Bool) (S : Finset ι) (k : Momentum) :
    gap (chooseLine z c) k * jet z u q M (c::cs) S k =
      jet z u q M cs S k+∑ i∈S,diracSlash (u i)*walk M q i
        (jet z u q M (c::cs) (S.erase i)) k := by
  rw [jet_cons,← mul_assoc,gap_kernel,one_mul]

theorem jet_induct (P : List Bool → Finset ι → Prop)
    (start : ∀ S,P [] S)
    (stepper : ∀ c cs S,P cs S → (∀ i∈S,P (c::cs) (S.erase i)) → P (c::cs) S)
    (cs : List Bool) (S : Finset ι) : P cs S := by
  induction cs generalizing S with
  | nil => exact start _
  | cons c cs ih =>
    refine Finset.strongInductionOn S ?_
    intro T h
    exact stepper c cs T (ih T) (fun i hi => h _ (Finset.erase_ssubset hi))

theorem empty_walk (M : Finset ι) (i : ι) (q : ι → Momentum) (h : i∉M)
    (f : Momentum → Spin) (k : Momentum) :
    walk M q i f k=f (k+q i) := if_neg h

end UV.PairPlane.Diagonal

end

/-! All labelled expansions with an arbitrary subset of potentials
subtracted at the root are smooth words in the sense of the
translation estimates. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι] {n : ℕ}
    {w : X → ℝ} {u q : X → ι → Momentum} {F : Symbol X}

theorem walk_word (M : Finset ι) (i : ι) (hq : Continuous (fun x => q x i))
    (h : Word X n F) : Word X n (fun x k => walk M (q x) i (F x) k) := by
  by_cases hi : i∈M
  · simp only [walk,if_pos hi,sub_eq_add_neg]
    exact (shift hq h).add h.neg
  · simp only [walk,if_neg hi]
    exact shift hq h

theorem pole_word (s c : Bool) (hw : Continuous w) :
    Word X (if c then 1 else 0) (fun x k => kernel (chooseLine (w x,s) c) k) := by
  cases c
  · simpa [chooseLine] using (Word.pole s hw (p:=fun _ => 0) continuous_const)
  · simpa [chooseLine] using (Word.anchor (p:=fun _ : X => 0) continuous_const)

theorem free_pole (s c : Bool) (hw : Continuous w) :
    Word X 0 (fun x k => kernel (chooseLine (w x,s) c) k) := by
  cases c
  · exact pole_word s false hw
  · simpa [chooseLine,fixed] using (Word.pole true (z:=fun _ : X => 0)
      continuous_const (p:=fun _ => 0) continuous_const)

theorem jets_word (s : Bool) (hw : Continuous w) (hu : ∀ i,Continuous (fun x => u x i))
    (hn : ∀ x i,‖u x i‖≤1) (hq : ∀ i,Continuous (fun x => q x i))
    (M : Finset ι) (cs : List Bool) (S : Finset ι) :
    Word X (grade cs) (fun x k => jet (w x,s) (u x) (q x) M cs S k) := by
  induction cs,S using jet_induct with
  | start S =>
    simp only [jet,grade]
    by_cases h : S=∅
    · simp only [if_pos h];exact .id
    · simp only [if_neg h];exact .vanish _
  | stepper c cs S ih jf =>
    conv => arg 3; ext x k; rw [jet_cons,mul_add]
    refine ((pole_word s c hw).mul ih).add ?_
    have hs : Word X (grade (c::cs)) (fun x k => ∑ i∈S,diracSlash (u x i) *
        walk M (q x) i (jet (w x,s) (u x) (q x) M (c::cs) (S.erase i)) k) := by
      apply word_sum S
      intro i hi
      have h := (Word.spin (hu i) (fun x => hn x i)).mul (walk_word M i (hq i) (jf i hi))
      rw [zero_add] at h
      exact h
    have h := (free_pole s c hw).mul hs
    rw [zero_add] at h
    exact h

end UV.PairPlane.Diagonal

end

/-! Extract one transfer length for each labelled potential. A
single continuous word realizes the quotient at all lengths, with
no division by a zero momentum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι]
    {w : X → ℝ} {u v : X → ι → Momentum} {r : X → ι → ℝ}

theorem normalize_jet (s : Bool) (hw : Continuous w)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i)) (hv : ∀ i,Continuous (fun x => v x i))
    (hd : ∀ x i,‖v x i‖≤1) (M : Finset ι) (cs : List Bool) (S : Finset ι) (hs : S⊆M) :
    ∃ F,Word X (grade cs) F ∧ ∀ x k,
      jet (w x,s) (u x) (fun i => r x i • v x i) M cs S k=
        (∏ i∈S,r x i) • F x k := by
  induction cs,S using jet_induct with
  | start S =>
    by_cases h : S=∅
    · exact ⟨_,.id,by simp [h,jet]⟩
    · exact ⟨_,.vanish _,by simp [h,jet]⟩
  | stepper c cs S ih jf =>
    obtain ⟨A,hA,eA⟩ := ih hs
    have hm (i) (hi : i∈S) : ∃ F,Word X (grade (c::cs)) F ∧ ∀ x k,
        diracSlash (u x i)*walk M (fun j => r x j • v x j) i
          (jet (w x,s) (u x) (fun j => r x j • v x j) M (c::cs) (S.erase i)) k =
          (∏ j∈S,r x j) • F x k := by
      obtain ⟨B,hB,eB⟩ := jf i hi ((Finset.erase_subset i S).trans hs)
      obtain ⟨C,hC,eC⟩ := take_mark (hr i) (hv i) (fun x => hd x i) hB
      have h := (Word.spin (hu i) (fun x => hn x i)).mul hC
      rw [zero_add] at h
      refine ⟨_,h,?_⟩
      intro x k
      rw [walk,if_pos (hs hi),eB,eB,←smul_sub,eC,smul_smul,
        Finset.prod_erase_mul _ _ hi,mul_smul_comm]
    choose! B hB eB using hm
    have h := (free_pole s c hw).mul (word_sum S hB)
    rw [zero_add] at h
    refine ⟨_,((pole_word s c hw).mul hA).add h,?_⟩
    intro x k
    rw [jet_cons,eA,Finset.sum_congr rfl (fun i hi => eB i hi x k),←Finset.smul_sum,
      ←smul_add,mul_smul_comm,mul_add]

end UV.PairPlane.Diagonal

end

/-! A labelled coefficient only depends on source data at its
own labels. This permits changing one transfer, including to zero,
without a distinctness assumption on the other modes. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M N : Finset ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool}

theorem jet_local (hm : ∀ i∈S, i∈M ↔ i∈N) (hq : ∀ i∈S,q i=r i) :
    jet z u q M cs S=jet z u r N cs S := by
  induction cs,S using jet_induct with
  | start => funext k;rw [jet,jet]
  | stepper c cs S ih jf =>
    funext k
    rw [jet_cons z u q M,jet_cons z u r N,ih hm hq]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := jf i hi (fun j hj => hm j (Finset.mem_of_mem_erase hj))
      (fun j hj => hq j (Finset.mem_of_mem_erase hj))
    simp only [e,walk,hm i hi,hq i hi]

theorem jet_omit {a : ι} (ha : a∉S) (hr : ∀ i,i≠a → q i=r i) :
    jet z u q M cs S=jet z u r M cs S :=
  jet_local (fun _ _ => Iff.rfl) (fun i hi => hr i (by rintro rfl;contradiction))

end UV.PairPlane.Diagonal

end

/-! The finite Ward identity inserts one longitudinal displacement in
all possible positions, including the boundaries between consecutive
resolvents. No differentiation of momentum conservation is involved. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool} {t : ℝ}

theorem shift_walk {A B : Momentum → Spin} (i : ι) (v : Momentum)
    (e : ∀ k,A (k+v)-A k=t • B k) (he : q i=r i) (k : Momentum) :
    walk M q i A (k+v)-walk M q i A k=t • walk M r i B k := by
  unfold walk
  by_cases h : i∈M
  · rw [if_pos h,if_pos h,if_pos h,←he,show k+v+q i=k+q i+v by abel,
      sub_sub_sub_comm,e,e,smul_sub]
  · rw [if_neg h,if_neg h,if_neg h,←he,show k+v+q i=k+q i+v by abel,e]

theorem shift_gap (w : Line) (v k : Momentum) (A B : Spin) :
    gap w k*(A-B)=gap w (k+v)*A-gap w k*B+diracSlash v*A := by
  have h : gap w (k+v)=gap w k-diracSlash v := by
    rw [gap,gap,diracSlash_add,sub_sub]
  rw [mul_sub,h,sub_mul]
  abel

theorem shift_insert (hm : a∉M) (ha : a∉S)
    (hr : ∀ i,i≠a → q i=r i) (hv : r a=t • u a) (k : Momentum) :
    jet z u q M cs S (k+t • u a)-jet z u q M cs S k=
      t • jet z u r M cs (insert a S) k := by
  induction cs,S using jet_induct generalizing k with
  | start S => simp [jet]
  | stepper c cs S ih jf =>
    have hs : ∀ i∈S,i≠a := fun i hi => by rintro rfl;contradiction
    apply_fun (fun T => gap (chooseLine z c) k*T) using
      Function.LeftInverse.injective (g:=fun T => kernel (chooseLine z c) k*T)
        (by intro T;dsimp;rw [←mul_assoc,kernel_gap,one_mul])
    dsimp only
    rw [shift_gap,step,step,mul_smul_comm,step,Finset.sum_insert ha,
      Finset.erase_insert ha,empty_walk _ _ _ hm,hv,jet_omit ha hr (u:=u) (z:=z)
        (M:=M) (cs:=c::cs),diracSlash_real_smul,real_spin,smul_mul_assoc,
      add_sub_add_comm,ih ha,←Finset.sum_sub_distrib,smul_add,smul_add,Finset.smul_sum]
    have eq (i) (hi : i∈S) :
        diracSlash (u i) * walk M q i (jet z u q M (c::cs) (S.erase i)) (k+t • u a) -
        diracSlash (u i) * walk M q i (jet z u q M (c::cs) (S.erase i)) k =
        t • (diracSlash (u i) * walk M r i
          (jet z u r M (c::cs) ((insert a S).erase i)) k) := by
      have hh : a∉S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne (hs i hi),←mul_sub,
        shift_walk i _ (jf i hi hh) (hr i (hs i hi)),mul_smul_comm]
    rw [Finset.sum_congr rfl eq]
    abel

end UV.PairPlane.Diagonal

end

/-! Subtracting the constant mode at one additional potential gives
exactly the zero-transfer coefficient on that label. All other
subtractions are kept in place. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool}

theorem walk_sub {A B C : Momentum → Spin} {i : ι}
    (hi : i≠a) (e : ∀ k,A k-B k=C k) (he : q i=r i) (k : Momentum) :
    walk M q i A k-walk (insert a M) q i B k=walk M r i C k := by
  have hn : i∈insert a M ↔ i∈M := by simp [hi]
  simp only [walk,hn,←he]
  split
  · rw [sub_sub_sub_comm,e,e]
  · exact e _

theorem constant_insert (hm : a∉M) (ha : a∈S)
    (hr : ∀ i,i≠a → q i=r i) (hv : r a=0) (k : Momentum) :
    jet z u q M cs S k-jet z u q (insert a M) cs S k=
      jet z u r M cs S k := by
  induction cs,S using jet_induct generalizing k with
  | start S =>
    have h : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨a,ha⟩
    simp [jet,h]
  | stepper c cs S ih jf =>
    rw [jet_cons z u q M,jet_cons z u q (insert a M),jet_cons z u r M,←mul_sub,
      add_sub_add_comm,ih ha,←Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [←mul_sub]
    congr 1
    by_cases hia : i=a
    · subst i
      have h₁ : jet z u q (insert a M) (c::cs) (S.erase a)=jet z u q M (c::cs) (S.erase a) :=
        jet_local (fun j hj => by simp [Finset.ne_of_mem_erase hj]) (fun _ _ => rfl)
      have h₂ : jet z u q M (c::cs) (S.erase a)=jet z u r M (c::cs) (S.erase a) :=
        jet_omit (Finset.notMem_erase _ _) hr
      simp only [h₁,h₂,walk,hm,Finset.mem_insert_self,if_true,if_false,hv,add_zero]
      abel
    · exact walk_sub hia (jf i hi (Finset.mem_erase.mpr ⟨Ne.symm hia,ha⟩)) (hr i hia) k

end UV.PairPlane.Diagonal

end

/-! Cancellation of a constant insertion under the charged integral.
First take a nonzero displacement along the source vector and
integrate the exact finite Ward identity by translation invariance.
Continuity in the displacement then handles the constant field. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u : ι → Momentum} (hu : ∀ i,‖u i‖≤1) (q : ι → Momentum) (z : Line)
include hu

theorem full_int (M S : Finset ι) : Integrable (jet z u q M packet S) := by
  have h := jets_word (X:=Unit) (u:=fun _ => u) (q:=fun _ => q) (w:=fun _ => z.1)
    z.2 continuous_const (fun _ => continuous_const) (fun _ => hu)
    (fun _ => continuous_const) M packet S
  rw [packet_grade] at h
  exact word_int h ()

theorem longitudinal_zero (hm : a∉M) (ha : a∉S) :
    (∫ k,jet z u (Function.update q a 0) M packet (insert a S) k)=0 := by
  let r := fun (t : ℝ) => Function.update q a (t • u a)
  let J := fun t k => jet z u (r t) M packet (insert a S) k
  have hq (i : ι) : Continuous (fun t => r t i) := by
    by_cases h : i=a
    · subst i; simp only [r,Function.update_self];fun_prop
    · simp only [r,Function.update_of_ne h];exact continuous_const
  have h := jets_word (u:=fun _ => u) (q:=r) (w:=fun _ => z.1) z.2 continuous_const
    (fun _ => continuous_const) (fun _ => hu) hq M packet (insert a S)
  rw [packet_grade] at h
  have hc : Continuous (fun t => ∫ k,J t k) := word_cont h
  have he (t : ℝ) (ht : t≠0) : (∫ k,J t k)=0 := by
    let A := jet z u q M packet S
    have ha' : Integrable A := full_int hu q z M S
    have hs (k) : t • J t k = A (k+t • u a)-A k :=
      (shift_insert (u:=u) (z:=z) (cs:=packet) hm ha
        (fun i hi => (Function.update_of_ne hi _ _).symm) (Function.update_self _ _ _) k).symm
    have ht' : t • (∫ k,J t k)=0 := by
      rw [←integral_smul]
      simp_rw [hs]
      rw [integral_sub (ha'.comp_add_right _) ha',integral_add_right_eq_self,sub_self]
    exact (smul_eq_zero.mp ht').resolve_left ht
  have hlim : Tendsto (fun t => ∫ k,J t k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t (ne_of_gt (mem_Ioi.mp ht))).symm
  have h0 := tendsto_nhds_unique (hc.continuousWithinAt (x:=0)) hlim
  simpa only [J,r,zero_smul] using h0

theorem subtract_one (hm : a∉M) (ha : a∈S) :
    (∫ k,jet z u q M packet S k)=(∫ k,jet z u q (insert a M) packet S k) := by
  apply sub_eq_zero.mp
  rw [←integral_sub (full_int hu q z _ _) (full_int hu q z _ _)]
  have he := longitudinal_zero hu q z hm (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at he
  apply Eq.trans _ he
  exact integral_congr_ae (ae_of_all _ fun k => constant_insert hm ha
    (fun i hi => (Function.update_of_ne hi _ _).symm) (Function.update_self _ _ _) k)

theorem gauge_at_root (S : Finset ι) :
    (∫ k,jet z u q ∅ packet S k)=(∫ k,jet z u q S packet S k) := by
  suffices ∀ M : Finset ι, M⊆S →
      (∫ k,jet z u q ∅ packet S k)=(∫ k,jet z u q M packet S k) from this S le_rfl
  intro M
  induction M using Finset.induction_on with
  | empty => exact fun _ => rfl
  | @insert a M ha ih =>
    intro h
    exact (ih ((Finset.subset_insert _ _).trans h)).trans
      (subtract_one hu q z ha (h (Finset.mem_insert_self _ _)))

theorem charge_tadpole (a : ι) (h : q a=0) :
    (∫ k,jet z u q ∅ packet {a} k)=0 := by
  have he : Function.update q a (0:Momentum)=q := by
    rw [←h,Function.update_eq_self]
  simpa [he] using longitudinal_zero hu q z (M:=∅) (S:=∅)
    (Finset.notMem_empty a) (Finset.notMem_empty a)

end UV.PairPlane.Diagonal

end

