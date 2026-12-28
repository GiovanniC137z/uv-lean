import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import UV.CliffordWard
import Mathlib.Analysis.CStarAlgebra.Matrix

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

theorem kernel_gap (z : Line) (p : Momentum) : kernel z p*gap z p=1 :=
  mul_eq_one_comm.mp (gap_kernel z p)

theorem kernel_shift (z : Line) (p q : Momentum) :
    kernel z (p+q)-kernel z p=kernel z (p+q)*diracSlash q*kernel z p := by
  have he : diracSlash q=gap z p-gap z (p+q) := by
    rw [gap,gap,diracSlash_add]
    abel
  rw [he,mul_sub,sub_mul,kernel_gap,mul_assoc,gap_kernel,mul_one,one_mul]

theorem kernel_cont (s : Bool) : Continuous (fun a : ℝ × Momentum => kernel (a.1,s) a.2) := by
  have hd : Continuous (fun a : ℝ × Momentum => denom (a.1,s) a.2) := by
    unfold denom param rim point
    fun_prop
  have hn : Continuous (fun a : ℝ × Momentum => numerator (a.1,s) a.2) := by
    unfold numerator param rim point
    exact Continuous.add (by fun_prop) (slash_cont.comp continuous_snd)
  exact (hd.inv₀ (fun _ => denom_ne _ _)).smul hn

theorem kernel_at (z : Line) : Continuous (kernel z) :=
  (kernel_cont z.2).comp (continuous_const.prodMk continuous_id)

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
  | add {n F G} (hf : Word X n F) (hg : Word X n G) :
      Word X n (fun x k => F x k + G x k)
  | mul {n m F G} (hf : Word X n F) (hg : Word X m G) :
      Word X (n+m) (fun x k => F x k * G x k)

variable {n : ℕ} {F : Symbol X}

theorem smooth (h : Word X n F) : Continuous (Function.uncurry F) := by
  induction h with
  | vanish | id => exact continuous_const
  | spin hu _ => exact (slash_cont.comp hu).comp continuous_fst
  | pole s hz hp =>
    exact (kernel_cont s).comp ((hz.comp continuous_fst).prodMk
      (continuous_snd.add (hp.comp continuous_fst)))
  | anchor hp =>
    exact (kernel_at _).comp (continuous_snd.add (hp.comp continuous_fst))
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem shift {q : X → Momentum} (hq : Continuous q) (h : Word X n F) :
    Word X n (drag q F) := by
  induction h with
  | vanish => exact .vanish _
  | id => exact .id
  | spin hu hb => exact .spin hu hb
  | pole s hz hp => simpa only [drag,add_assoc] using Word.pole s hz (hq.add hp)
  | anchor hp => simpa only [drag,add_assoc] using Word.anchor (hq.add hp)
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
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,Complex.ofReal_smul]
    simp only [q,Pi.add_apply,add_comm (p x) _,add_assoc]
  | @anchor p hp =>
    refine ⟨_, ((Word.pole (z:=fun _ : X => 0) true continuous_const
      (hq.add hp)).mul hs).mul (Word.anchor hp),?_⟩
    intro x k
    rw [show k+r x • v x+p x=k+p x+r x • v x by abel,kernel_shift,diracSlash_real_smul,
      mul_smul_comm,smul_mul_assoc,Complex.ofReal_smul]
    simp only [fixed,q,Pi.add_apply,add_comm (p x) _,add_assoc]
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

