import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import UV.CliffordWard
import Mathlib.Analysis.CStarAlgebra.Matrix
import UV.ContinueNormalPhotonEnvelope
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import UV.PairPlaneArgument
import Mathlib.MeasureTheory.Integral.Prod
import UV.PairPlaneTime
import Mathlib.MeasureTheory.Integral.Pi
import UV.PairPlanePhoton
import UV.ContinueWilsonIncidenceRouting
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Shift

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

def point (x y : ℝ) : ℂ := x+y*Complex.I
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
      (2*Complex.I)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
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
      (2*Complex.I*f p)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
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
      Complex.I*(wall f p (-R)-wall f p R)+
      (2*Complex.I*f p)*(∫ x in -R..R,(((1+(x-p)^2)⁻¹:ℝ):ℂ)) := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope f (p:ℂ)) (point (-R) (-1)) (point R 1)
    ((slide hf p).mono (by
      intro z hz
      have h : z.im ∈ uIcc (point (-R) (-1)).im (point R 1).im := hz.2
      rw [point_im,point_im,uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at h
      exact abs_le.mpr h))
  have hd := (slide_cont hf p false).intervalIntegrable (-R) R (μ:=volume)
  have hu := (slide_cont hf p true).intervalIntegrable (-R) R (μ:=volume)
  have hb := ((row_integral p).1.const_mul (2*Complex.I*f p)).intervalIntegrable (a:= -R) (b:=R)
  simp_rw [divide_rim f p]
  rw [intervalIntegral.integral_add (hd.sub hu) hb,intervalIntegral.integral_sub hd hu,
    intervalIntegral.integral_const_mul]
  simp only [point_re,point_im,smul_eq_mul] at hr
  change (∫ x in -R..R,dslope f (p:ℂ) (rim x false)) -
    (∫ x in -R..R,dslope f (p:ℂ) (rim x true)) +
    Complex.I*wall f p R-Complex.I*wall f p (-R)=0 at hr
  linear_combination hr

theorem contour_limit (p : ℝ) :
    Tendsto (fun R => ∫ x in -R..R,boundary f p x) atTop (𝓝 (2*Complex.I*f p*Real.pi)) := by
  have hx : Tendsto (fun r : ℝ => |r|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ h => (abs_of_nonneg h).symm)
  have h₁ := wall_limit hf p (X:=fun r => -r) (by simp only [abs_neg];exact hx)
  have h₂ := wall_limit hf p (X:=fun r => r) hx
  have h₃ := intervalIntegral_tendsto_integral (row_integral p).1
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id
  rw [(row_integral p).2] at h₃
  simp_rw [contour hf p]
  simpa using ((h₁.sub h₂).const_mul Complex.I).add (h₃.const_mul (2*Complex.I*f p))

theorem contour_value (p : ℝ) (h : Integrable (boundary f p)) :
    (∫ x,boundary f p x)=2*Complex.I*f p*Real.pi :=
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

def weight (z : ℂ) := (Complex.I-z)^5*Complex.exp (-(z^2))
def costR (x : ℝ) := (10:ℝ)^5*Real.exp 1*Real.exp (-(1/2)*x^2)

theorem costR_int : Integrable costR :=
  (integrable_exp_neg_mul_sq (by norm_num : 0<(1/2:ℝ))).const_mul _

theorem costR_pos (x : ℝ) : 0 ≤ costR x := by unfold costR;positivity

theorem weight_bound (z : ℂ) (hz : z ∈ band) : ‖weight z‖≤costR z.re := by
  have hm : |z.im|≤1 := hz
  have hp : ‖Complex.I-z‖ ≤ 10*Real.exp (z.re^2/10) := by
    have hr := norm_le_abs_re_add_abs_im z
    have hh := Real.add_one_le_exp (z.re^2/10)
    apply (norm_sub_le Complex.I z).trans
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
    ((Complex.I-(p:ℂ))⁻¹)^5 * (∫ x,boundary weight p x)/(2*Complex.I*Real.pi)=
      (Real.exp (-(p^2)) : ℂ) := by
  rw [contour_value weight_frame _ (weighted_int p),weight,Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow]
  have hp : Complex.I-(p:ℂ)≠0 := by simpa [rim,point] using no_zero 0 true p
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
    rfl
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
      rw [Finset.erase_insert_of_ne (hs i hi).symm,←mul_sub,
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
      (∫ k,jet z u q ∅ packet S k)=(∫ k,jet z u q M packet S k) from this S (Finset.Subset.refl S)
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

/-! Finite Hermitian sections with the actual spin operator norm.
All resolvents use the same source-dependent Dirac matrix. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
abbrev Mat (J : Type) := Matrix J J ℂ
variable {J : Type} [Fintype J] [DecidableEq J]
    {B : Mat J} (h : IsHermitian B)

def rotation : (Mat J)ˣ :=
  ⟨h.eigenvectorUnitary,star (h.eigenvectorUnitary:Mat J),
    h.eigenvectorUnitary.property.2,h.eigenvectorUnitary.property.1⟩

def diagMap (f : J → ℂ) : Mat J :=
  (rotation h).val * diagonal f * ((rotation h)⁻¹).val

theorem diag_one : diagMap h (fun _ => 1)=1 := by
  rw [diagMap,diagonal_one,mul_one,Units.mul_inv]

theorem diag_mul (f g : J → ℂ) :
    diagMap h f*diagMap h g=diagMap h (fun i => f i*g i) := by
  simp only [diagMap,←Matrix.mul_assoc,Units.inv_mul_cancel_right]
  rw [Matrix.mul_assoc _ (diagonal f),diagonal_mul_diagonal]

theorem diag_smul (f : J → ℂ) (a : ℂ) :
    a • diagMap h f=diagMap h (fun i => a*f i) := by
  change _ = diagMap h (a • f)
  rw [diagMap,diagMap,diagonal_smul,mul_smul_comm,smul_mul_assoc]

theorem diag_sub (f g : J → ℂ) :
    diagMap h f-diagMap h g=diagMap h (fun i => f i-g i) := by
  rw [diagMap,diagMap,diagMap,←diagonal_sub,mul_sub,sub_mul]

theorem diag_matrix : B=diagMap h (fun i => ↑(h.eigenvalues i)) := h.spectral_theorem

def blockGap (z : Line) (B : Mat J) := param z • (1 : Mat J)-B
def blockR (z : Line) (B : Mat J) := (blockGap z B)⁻¹

theorem block_gap_diag (z : Line) :
    blockGap z B=diagMap h (fun i => param z-↑(h.eigenvalues i)) := by
  rw [blockGap,←diag_one h,diag_smul]
  conv_lhs => rhs;rw [diag_matrix h]
  rw [diag_sub]
  simp only [mul_one]

theorem block_right (z : Line) : blockGap z B*
    diagMap h (fun i => (param z-↑(h.eigenvalues i))⁻¹)=1 := by
  rw [block_gap_diag h,diag_mul]
  simp only [param,mul_inv_cancel₀ (no_zero _ _ _),diag_one]

theorem block_diag (z : Line) :
    blockR z B=diagMap h (fun i => (param z-↑(h.eigenvalues i))⁻¹) :=
  Matrix.inv_eq_right_inv (block_right h z)

include h
theorem block_id (z : Line) : blockGap z B*blockR z B=1 := by
  rw [block_diag h,block_right]

theorem block_id' (z : Line) : blockR z B*blockGap z B=1 :=
  Matrix.mul_eq_one_comm.mp (block_id h z)

end UV.PairPlane.Diagonal

end

/-! Gap and tail estimates independent of the dimension of the
Hermitian section. The second bound is only needed locally in the
background, for differentiation under a bounded open symbol. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {B : Mat J} (h : IsHermitian B)

omit [Nonempty J] in
theorem diag_le {f : J → ℂ} (hf : ∀ j,‖f j‖≤1) :
    ‖diagonal f‖≤1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖(diagonal f *ᵥ (v : J → ℂ)) i‖^2≤‖v i‖^2
  rw [Matrix.mulVec_diagonal,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf i)) _

theorem rotation_norm : ‖(rotation h).val‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,← CStarRing.norm_star_mul_self,one_pow]
  change ‖((rotation h)⁻¹).val * (rotation h).val‖=1
  rw [Units.inv_mul,norm_one]

theorem diag_bound {f : J → ℂ} (hf : ∀ j,‖f j‖≤1) :
    ‖diagMap h f‖≤1 := by
  have hi : ‖((rotation h)⁻¹).val‖=1 := by
    change ‖star (rotation h).val‖=1
    rw [norm_star,rotation_norm]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [hi,rotation_norm,one_mul,mul_one]
  exact diag_le hf

include h
theorem block_bound (z : Line) : ‖blockR z B‖≤1 := by
  rw [block_diag h]
  apply diag_bound
  intro i
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (rim_far _ _ _)

theorem block_tail (z : Line) : ‖blockR z B‖≤(1+‖B‖)*ray z.1 := by
  have he : param z • blockR z B=1+B*blockR z B := by
    have hh := block_id h z
    rw [blockGap,sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hb : ‖param z‖*‖blockR z B‖≤1+‖B‖ := by
    rw [← norm_smul,he]
    apply (norm_add_le _ _).trans
    rw [norm_one]
    exact add_le_add le_rfl ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (block_bound h z)))
  have hr : ray z.1=‖param z‖⁻¹ := by
    simpa [param] using (rim_abs z.1 0 z.2).symm
  have hp : 0<‖param z‖ := by
    have h' := rim_far z.1 z.2 0
    simpa [param] using zero_lt_one.trans_le h'
  rw [hr,←div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
  exact hb

end UV.PairPlane.Diagonal

end

/-! The source derivative of one resolvent. Only the value
at the evaluation point has to be Hermitian. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
    {B : Mat J} (h : IsHermitian B)

def gapUnit (z : Line) : (Mat J)ˣ :=
  ⟨blockGap z B,blockR z B,block_id h z,block_id' h z⟩

include h

theorem block_vary (z : Line) {P : ℝ → Mat J} {t : ℝ} {V : Mat J}
    (hp : HasDerivAt P V t) (he : P t=B) :
    HasDerivAt (fun r => blockR z (P r)) (blockR z B*V*blockR z B) t := by
  have hf : HasDerivAt (fun r => blockGap z (P r)) (-V) t := hp.const_sub _
  have hi := hasFDerivAt_ringInverse (𝕜:=ℝ) (gapUnit h z)
  have hg : (gapUnit h z).val=blockGap z (P t) := by rw [he];rfl
  rw [hg] at hi
  have hd := hi.comp_hasDerivAt t hf
  have heq : (fun r => blockR z (P r))=fun r => Ring.inverse (blockGap z (P r)) :=
    funext fun _ => Matrix.nonsing_inv_eq_ringInverse _
  rw [heq]
  convert hd using 1
  change _ = -(blockR z B*(-V)*blockR z B)
  rw [mul_neg,neg_mul,neg_neg]

theorem block_cont (s : Bool) : Continuous (fun x => blockR (x,s) B) := by
  have hf : Continuous (fun x => blockGap (x,s) B) := by
    cases s <;> simp [blockGap,param,rim,point] <;> fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have hu : IsUnit (blockGap (x,s) B) := ⟨gapUnit h (x,s),rfl⟩
  simp only [blockR,Matrix.nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse (𝕜:=ℝ) hu).continuousAt.comp
    (f:=fun w => blockGap (w,s) B) (hf.continuousAt (x:=x))

end UV.PairPlane.Diagonal

end

/-! All labelled Dyson coefficients of the gauged packet. An
arbitrary finite Hermitian section may be used. A label is placed
at each admissible occurrence, regardless of multiplicities in V. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

def response (z : Line) (B : Mat J) (V : ι → Mat J) :
    List Bool → Finset ι → Mat J
  | [],S => if S=∅ then 1 else 0
  | c::cs,S => blockR (chooseLine z c) B *
      (response z B V cs S + ∑ i∈S.attach,V i.val*response z B V (c::cs) (S.erase i.val))
termination_by cs S => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

theorem response_cons (z : Line) (B : Mat J) (V : ι → Mat J)
    (c : Bool) (cs : List Bool) (S : Finset ι) :
    response z B V (c::cs) S = blockR (chooseLine z c) B *
      (response z B V cs S + ∑ i∈S,V i*response z B V (c::cs) (S.erase i)) := by
  rw [response]
  congr 2
  exact Finset.sum_attach S (fun i => V i*response z B V (c::cs) (S.erase i))

theorem response_cont {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (cs : List Bool) (S : Finset ι) (s : Bool) :
    Continuous (fun w => response (w,s) B V cs S) := by
  induction cs,S using jet_induct with
  | start S => simp only [response];exact continuous_const
  | stepper c cs S ih jf =>
    have hc : Continuous (fun w => blockR (chooseLine (w,s) c) B) := by
      cases c
      · exact block_cont h s
      · exact continuous_const (y:=blockR fixed B)
    conv => arg 1;ext w;rw [response_cons]
    exact hc.mul (ih.add (continuous_finset_sum _ fun i hi => continuous_const.mul (jf i hi)))

theorem response_fresh (z : Line) (V : ι → Mat J) (cs : List Bool)
    (S : Finset ι) {a : ι} (ha : a∉S)
    {P : ℝ → Mat J} {t : ℝ} (hp : HasDerivAt P (V a) t) (h : IsHermitian (P t)) :
    HasDerivAt (fun r => response z (P r) V cs S)
      (response z (P t) V cs (insert a S)) t := by
  induction cs,S using jet_induct with
  | start S => simp only [response,Finset.insert_ne_empty,if_false];exact hasDerivAt_const _ _
  | stepper c cs S ih jf =>
    have h₀ := block_vary h (chooseLine z c) hp rfl
    have hd := HasDerivAt.fun_sum (u:=S) (fun i hi =>
      (jf i hi (fun hh => ha (Finset.mem_of_mem_erase hh))).const_mul (V i))
    have hh := h₀.fun_mul ((ih ha).fun_add hd)
    conv => arg 1;ext r;rw [response_cons]
    convert hh using 1
    rw [response_cons,Finset.sum_insert ha,Finset.erase_insert ha]
    have e : ∀ i∈S, (insert a S).erase i=insert a (S.erase i) :=
      fun i hi => Finset.erase_insert_of_ne (by rintro rfl; contradiction)
    rw [Finset.sum_congr rfl (fun i hi => congrArg
      (fun R => V i*response z (P t) V (c::cs) R) (e i hi))]
    rw [response_cons z (P t) V c cs S]
    simp only [mul_add,Matrix.mul_assoc,Finset.mul_sum]
    abel

end UV.PairPlane.Diagonal

end

/-! Uniform bounds for the full packet at each fixed source order,
on every real Hermitian background. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]

def costPacket (V : ι → Mat J) : List Bool → Finset ι → ℝ
  | [],S => if S=∅ then 1 else 0
  | c::cs,S => costPacket V cs S +
      ∑ i∈S.attach,‖V i.val‖*costPacket V (c::cs) (S.erase i.val)
termination_by cs S => cs.length+S.card
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first | omega | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem i.property) _

omit [Nonempty J] in
theorem packet_cons (V : ι → Mat J) (c : Bool) (cs : List Bool) (S : Finset ι) :
    costPacket V (c::cs) S=costPacket V cs S +
      ∑ i∈S,‖V i‖*costPacket V (c::cs) (S.erase i) := by
  rw [costPacket]
  congr 1
  exact Finset.sum_attach S (fun i => ‖V i‖*costPacket V (c::cs) (S.erase i))

theorem response_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (cs : List Bool) (S : Finset ι) :
    ‖response z B V cs S‖ ≤ costPacket V cs S := by
  induction cs,S using jet_induct with
  | start S => by_cases hs : S=∅ <;> simp [response,costPacket,hs]
  | stepper c cs S ih jf =>
    rw [response_cons,packet_cons]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (block_bound h _)).trans
    apply (norm_add_le _ _).trans
    refine add_le_add ih ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
    intro i hi
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (jf i hi) (norm_nonneg _))

omit [Nonempty J] in
theorem response_singleton (B : Mat J) (V : ι → Mat J) (z : Line) :
    response z B V [false] ∅ = blockR z B := by
  rw [response_cons]
  simp [response.eq_1,chooseLine]

theorem single_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (S : Finset ι) :
    ‖response z B V [false] S‖ ≤ ‖blockR z B‖*costPacket V [false] S := by
  rw [response_cons,packet_cons]
  apply (norm_mul_le _ _).trans
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (response_bound h V z [] S) ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))))
    (norm_nonneg _)
  intro i _
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (response_bound h V z [false] (S.erase i)) (norm_nonneg _))

theorem open_bound {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (z : Line) (S : Finset ι) (hs : S≠∅) :
    ‖response z B V [false] S‖ ≤
      ((1+‖B‖)*ray z.1)^2*costPacket V [false] S := by
  have he : ‖response z B V [false] S‖ ≤ ‖blockR z B‖^2*costPacket V [false] S := by
    rw [response_cons,packet_cons]
    simp only [response.eq_1,costPacket.eq_1,if_neg hs,zero_add]
    conv_rhs => rw [sq,mul_assoc,Finset.mul_sum]
    apply (norm_mul_le _ _).trans
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
      (norm_nonneg _)
    intro i _
    rw [mul_left_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (single_bound h V z _) (norm_nonneg _))
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (block_tail h z) _)
    ((norm_nonneg _).trans (response_bound h V z _ _)))

end UV.PairPlane.Diagonal

end

/-! Two source integrals on the same spectral strip. In the open
integral subtract the scalar value at the origin only in the
unmarked term. Every marked open coefficient uses the actual
inverse, with no subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

inductive Rule where
  | closed
  | charged (f : ℂ → ℂ) (hf : Frame f)

def profile : Rule → List Bool
  | .closed => packet
  | .charged _ _ => [false]

def mult : Rule → ℂ → ℂ
  | .closed => weight
  | .charged f _ => f

def base : Rule → ℂ → ℂ
  | .closed => fun _ => 0
  | .charged _ _ => fun z => z⁻¹

def origin : Rule → ℂ
  | .closed => 0
  | .charged f _ => f 0

def value : Rule → ℝ → ℂ
  | .closed => fun p => (Real.exp (-(p^2)) : ℂ)
  | .charged f _ => fun p => f p

def part (D : Rule) (s : Bool) (B : Mat J) (V : ι → Mat J) (S : Finset ι) (w : ℝ) :=
  mult D (rim w s) • (response (w,s) B V (profile D) S -
    if S=∅ then base D (rim w s) • (1 : Mat J) else 0)

def denomC := 2*Complex.I*Real.pi

def coefficient (D : Rule) (B : Mat J) (V : ι → Mat J) (S : Finset ι) : Mat J :=
  (if S=∅ then origin D • (1 : Mat J) else 0) +
    denomC⁻¹ • ((∫ w,part D false B V S w)-(∫ w,part D true B V S w))

theorem mult_cont (D : Rule) (s : Bool) : Continuous (fun w => mult D (rim w s)) := by
  have h : Frame (mult D) := by
    cases D with
    | closed => exact weight_frame
    | charged f hf => exact hf
  exact h.1.continuousOn.comp_continuous (rim_cont s) fun w => rim_mem w s

theorem rim_ne (w : ℝ) (s : Bool) : rim w s ≠ 0 := by simpa using no_zero w s 0

theorem base_cont (D : Rule) (s : Bool) : Continuous (fun w => base D (rim w s)) := by
  cases D with
  | closed => exact continuous_const
  | charged => exact (rim_cont s).inv₀ (fun w => rim_ne w s)

theorem part_cont (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (S : Finset ι) (s : Bool) : Continuous (part D s B V S) := by
  unfold part
  refine (mult_cont D s).smul ((response_cont h V _ _ s).sub ?_)
  by_cases hs : S=∅
  · simp only [if_pos hs];exact (base_cont D s).smul continuous_const
  · simp only [if_neg hs];exact continuous_const

theorem part_fresh (D : Rule) (s : Bool) (V : ι → Mat J) (S : Finset ι)
    {a : ι} (ha : a∉S) {P : ℝ → Mat J} {t : ℝ} (hp : HasDerivAt P (V a) t)
    (h : IsHermitian (P t)) (w : ℝ) :
    HasDerivAt (fun r => part D s (P r) V S w) (part D s (P t) V (insert a S) w) t := by
  unfold part
  simp only [Finset.insert_ne_empty,if_false,sub_zero]
  exact ((response_fresh (w,s) V (profile D) S ha hp h).sub_const
    (if S=∅ then base D (rim w s) • (1 : Mat J) else 0)).const_smul (mult D (rim w s))

end UV.PairPlane.Diagonal

end

/-! An integrable contour majorant on every bounded set of
Hermitian backgrounds, for each finite set of labels. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]

theorem ray_int : Integrable (fun w : ℝ => ray w^2) := by
  simp only [ray_sq]
  exact Integrable.of_integral_ne_zero (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)

theorem rim_ray (w : ℝ) (s : Bool) : ‖rim w s‖⁻¹=ray w := by
  simpa using rim_abs w 0 s

omit [Nonempty J] in
theorem sub_identity {B : Mat J} (h : IsHermitian B) (z : Line) :
    blockR z B-(param z)⁻¹ • 1=(param z)⁻¹ • (B*blockR z B) := by
  have hi := block_id h z
  rw [blockGap,sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at hi
  have hp : param z≠0 := rim_ne _ _
  have e := congrArg (fun A : Mat J => (param z)⁻¹ • A) hi
  dsimp only at e
  rw [inv_smul_smul₀ hp,smul_add] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem raw_bound (V : ι → Mat J) (S : Finset ι)
    {B : Mat J} (h : IsHermitian B) {R : ℝ} (hr : ‖B‖≤R) (w : ℝ) (s : Bool) :
    ‖response (w,s) B V [false] S -
      (if S=∅ then (rim w s)⁻¹ • (1 : Mat J) else 0)‖ ≤
      ((1+R)^2*(1+costPacket V [false] S)) * ray w^2 := by
  have hr' := (norm_nonneg _).trans hr
  have hn := (norm_nonneg _).trans (response_bound h V (w,s) [false] S)
  have ha : 0≤ray w := (ray_pos w).le
  by_cases hs : S=∅
  · rw [if_pos hs,hs,response_singleton]
    change ‖blockR (w,s) B-(param (w,s))⁻¹ • 1‖≤_
    rw [sub_identity h,norm_smul,norm_inv,param,rim_ray]
    have hb := block_tail h (w,s)
    change ‖blockR (w,s) B‖≤(1+‖B‖)*ray w at hb
    subst S
    apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) ha).trans
    calc
      _ ≤ ray w*(R*((1+R)*ray w)) := by gcongr;exact hb.trans (by gcongr)
      _ = (R*(1+R))*ray w^2 := by ring
      _ ≤ _ := by
        rw [sq (1+R),mul_assoc (1+R) (1+R)]
        gcongr
        · linarith
        · exact le_mul_of_one_le_right (by linarith) (by linarith)
  · rw [if_neg hs,sub_zero]
    apply (open_bound h V (w,s) S hs).trans
    rw [mul_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
      hn (sq_nonneg _)) (sq_nonneg _)

theorem part_dom (D : Rule) (V : ι → Mat J) (S : Finset ι) (R : ℝ) :
    ∃ g : ℝ → ℝ,Integrable g ∧
      ∀ B : Mat J,IsHermitian B → ‖B‖≤R → ∀ s w,‖part D s B V S w‖≤g w := by
  cases D with
  | closed =>
    refine ⟨_,costR_int.mul_const (costPacket V packet S),fun B h _ s w => ?_⟩
    simp only [part,mult,profile,base,zero_smul,ite_self,sub_zero,norm_smul]
    have hw : ‖weight (rim w s)‖ ≤ costR w := by
      simpa only [rim,point_re] using weight_bound _ (rim_mem w s)
    exact mul_le_mul hw (response_bound h V (w,s) packet S) (norm_nonneg _) (costR_pos _)
  | charged f hf =>
    obtain ⟨C,hc⟩ := hf.2
    refine ⟨_,(ray_int.const_mul ((1+R)^2*(1+costPacket V [false] S))).const_mul C,
      fun B h hr s w => ?_⟩
    rw [part,norm_smul]
    exact mul_le_mul (hc _ (rim_mem w s)) (raw_bound V S h hr w s)
      (norm_nonneg _) ((norm_nonneg _).trans (hc _ (rim_mem w s)))

theorem part_int (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (S : Finset ι) (s : Bool) : Integrable (part D s B V S) := by
  obtain ⟨_,hg,he⟩ := part_dom D V S ‖B‖
  exact hg.mono' (part_cont D h V S s).aestronglyMeasurable (ae_of_all _ (he B h le_rfl s))

end UV.PairPlane.Diagonal

end

/-! Actual source derivatives, not formal placeholders. The identity
at every Hermitian background can be iterated in any order. All
labelled coefficients also make sense for complex source matrices. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J) (S : Finset ι)
    {a : ι} (ha : a∉S) (hv : IsHermitian (V a))

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem real_vary {A B : Mat J} (h : IsHermitian B) (u : IsHermitian A) (y : ℝ) :
    IsHermitian (B+y • A) := by
  change star B=B at h
  change star A=A at u
  change star (B+y • A)=_
  rw [star_add,star_smul,h,u,star_trivial]

include h ha hv
theorem part_step (s : Bool) :
    HasDerivAt (fun t : ℝ => ∫ w,part D s (B+t • V a) V S w)
      (∫ w,part D s B V (insert a S) w) 0 := by
  let P := fun t : ℝ => B+t • V a
  have hc (t : ℝ) : IsHermitian (P t) := real_vary h hv t
  have hp (t : ℝ) : HasDerivAt P (V a) t := by
    simpa only [one_smul,P] using ((hasDerivAt_id' t).smul_const (V a)).const_add B
  obtain ⟨g,hg,he⟩ := part_dom D V (insert a S) (‖B‖+‖V a‖)
  have hb (t : ℝ) (ht : t∈Metric.ball (0:ℝ) 1) : ‖P t‖≤‖B‖+‖V a‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa [Metric.mem_ball] using le_of_lt (Metric.mem_ball.mp ht)))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t => part D s (P t) V S) (F':=fun t => part D s (P t) V (insert a S))
    (μ:=volume) (x₀:=0) (bound:=g) zero_lt_one
    (Eventually.of_forall fun t => (part_cont D (hc t) V S s).aestronglyMeasurable)
    (part_int D (hc 0) V S s) (part_cont D (hc 0) V _ s).aestronglyMeasurable
    (ae_of_all _ fun w t ht => he (P t) (hc t) (hb t ht) s w) hg
    (ae_of_all _ fun w t _ => part_fresh D s V S ha (hp t) (hc t) w)).2
  simpa only [P,zero_smul,add_zero] using hd

theorem coefficient_step :
    HasDerivAt (fun t : ℝ => coefficient D (B+t • V a) V S)
      (coefficient D B V (insert a S)) 0 := by
  simp only [coefficient,Finset.insert_ne_empty,if_false,zero_add]
  exact (((part_step D h V S ha hv false).fun_sub
    (part_step D h V S ha hv true)).const_smul denomC⁻¹).const_add
    (if S=∅ then origin D • (1 : Mat J) else 0)

end UV.PairPlane.Diagonal

end

/-! Subtract the zero-eigenvalue kernel before integrating the
bounded open symbol. The remainder costs two Cauchy factors. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {f : ℂ → ℂ} (hf : Frame f)

def openSide (f : ℂ → ℂ) (s : Bool) (p w : ℝ) :=
  f (rim w s)*((rim w s-(p:ℂ))⁻¹-(rim w s)⁻¹)

include hf
theorem open_cont (s : Bool) (p : ℝ) : Continuous (fun w =>
    f (rim w s)/(rim w s-(p:ℂ))) :=
  (hf.1.continuousOn.comp_continuous (rim_cont s)
    (fun w => rim_mem w s)).div ((rim_cont s).sub continuous_const) (fun w => no_zero w s p)

theorem side_integrable (s : Bool) (p : ℝ) : Integrable (openSide f s p) := by
  obtain ⟨C,hc⟩ := hf.2
  have hn : ∀ w,(rim w s) ≠ 0 := fun w => by simpa using no_zero w s 0
  have hi : Integrable (fun w : ℝ => (1+w^2)⁻¹) :=
    Integrable.of_integral_ne_zero (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)
  have ht : Continuous (openSide f s p) := by
    have hh := (open_cont hf s p).sub (open_cont hf s 0)
    unfold openSide
    simpa only [ofReal_zero,sub_zero,div_eq_mul_inv,← mul_sub] using hh
  refine (((hi.comp_sub_right p).add hi).const_mul (C*‖(p:ℂ)‖)).mono'
    ht.aestronglyMeasurable ?_
  filter_upwards with w
  rw [openSide,inv_sub_inv (no_zero w s p) (hn w),sub_sub_cancel,
    div_eq_mul_inv,norm_mul,norm_mul,norm_inv,norm_mul,mul_inv,
    rim_abs,show ‖rim w s‖⁻¹=ray w by simpa using rim_abs w 0 s]
  have ha : ray (w-p)*ray w≤(1+(w-p)^2)⁻¹+(1+w^2)⁻¹ := by
    rw [←ray_sq,←ray_sq]
    nlinarith [sq_nonneg (ray (w-p)-ray w),sq_nonneg (ray w),sq_nonneg (ray (w-p))]
  rw [←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hc _ (rim_mem w s)) (norm_nonneg _))
    ha (mul_nonneg (ray_pos _).le (ray_pos _).le)
    (mul_nonneg ((norm_nonneg _).trans (hc _ (rim_mem w s))) (norm_nonneg _))

theorem side_open_value (p : ℝ) :
    ((∫ w,openSide f false p w)-(∫ w,openSide f true p w))=
      2*Complex.I*(f p-f 0)*Real.pi := by
  have hc (a : ℝ) : Continuous (boundary f a) :=
    (open_cont hf false a).sub (open_cont hf true a)
  have he (w : ℝ) : boundary f p w-boundary f 0 w =
      openSide f false p w-openSide f true p w := by
    simp only [boundary,openSide,ofReal_zero,sub_zero,div_eq_mul_inv]
    ring
  have ht := (contour_limit hf p).sub (contour_limit hf 0)
  have ha (R : ℝ) :
      (∫ w in -R..R,boundary f p w)-(∫ w in -R..R,boundary f 0 w)=
      ∫ w in -R..R,openSide f false p w-openSide f true p w := by
    rw [← intervalIntegral.integral_sub ((hc p).intervalIntegrable _ _)
      ((hc 0).intervalIntegrable _ _)]
    simp_rw [he]
  simp_rw [ha] at ht
  have hi := (side_integrable hf false p).sub (side_integrable hf true p)
  rw [← integral_sub (side_integrable hf false p) (side_integrable hf true p)]
  refine (tendsto_nhds_unique (intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id) ht).trans ?_
  push_cast
  ring

end UV.PairPlane.Diagonal

end

/-! Recover the exact scalar function in each spectral channel.
The two sides of the contour may be integrated separately after the
open subtraction, and in the closed case without any subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def scalarR (z : Line) (p : ℝ) : List Bool → ℂ
  | [] => 1
  | c::cs => (param (chooseLine z c)-(p:ℂ))⁻¹*scalarR z p cs
def scalarPart (D : Rule) (p : ℝ) (s : Bool) (w : ℝ) :=
  mult D (rim w s)*(scalarR (w,s) p (profile D)-base D (rim w s))

theorem scalar_closed (p : ℝ) (s : Bool) :
    scalarPart .closed p s=fun w =>
      ((Complex.I-(p:ℂ))⁻¹)^5*(weight (rim w s)/(rim w s-(p:ℂ))) := by
  funext w
  have he : param fixed=Complex.I := by simp [param,fixed,rim,point]
  simp only [scalarPart,mult,profile,base,packet,scalarR,chooseLine,Bool.false_eq_true,
    if_true,if_false,he,sub_zero,div_eq_mul_inv]
  change weight (rim w s)*((rim w s-(p:ℂ))⁻¹*_)=_
  ring

theorem scalar_open (p : ℝ) (s : Bool) (f : ℂ → ℂ) (hf : Frame f) :
    scalarPart (.charged f hf) p s=openSide f s p := by
  funext w
  simp [scalarPart,mult,profile,base,scalarR,chooseLine,param,openSide]

theorem scalar_int (D : Rule) (p : ℝ) (s : Bool) : Integrable (scalarPart D p s) := by
  cases D with
  | closed => rw [scalar_closed];exact (weighted_rim s p).const_mul _
  | charged f hf => rw [scalar_open];exact side_integrable hf s p

theorem scalar_value (D : Rule) (p : ℝ) :
    origin D + denomC⁻¹*((∫ w,scalarPart D p false w)-
      (∫ w,scalarPart D p true w))=value D p := by
  cases D with
  | closed =>
    rw [origin,zero_add,scalar_closed,scalar_closed,integral_const_mul,integral_const_mul,
      ←mul_sub,←integral_sub (weighted_rim false p) (weighted_rim true p),mul_comm,←div_eq_mul_inv]
    exact heat_value p
  | charged f hf =>
    rw [origin,scalar_open,scalar_open,side_open_value hf,value,denomC]
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

end UV.PairPlane.Diagonal

end

/-! The unmarked operator is precisely the functional calculus of
the source, before any variations. Evaluation commutes with the
finite spectral resolution even at coincident eigenvalues. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B)

def projection (i : J) : Mat J :=
  (rotation h).val*Matrix.single i i 1*((rotation h)⁻¹).val

theorem finite_spectrum (f : J → ℂ) :
    diagMap h f=∑ i,f i • projection h i := by
  have he : diagonal f=∑ i,f i • (Matrix.single i i 1 : Mat J) := by
    ext a b
    rw [Matrix.sum_apply,Finset.sum_eq_single a]
    · by_cases ha : a=b
      · subst b; simp [Matrix.single]
      · simp [Matrix.single,ha]
    · intro i _ hi
      simp [Matrix.single,hi]
    · simp
  rw [diagMap,he]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,projection]

theorem integrate_spectrum {f : J → ℝ → ℂ} (hi : ∀ i,Integrable (f i)) :
    (∫ w,diagMap h (fun i => f i w)) = diagMap h (fun i => ∫ w,f i w) := by
  simp_rw [finite_spectrum h]
  rw [integral_finset_sum _ (fun i _ => (hi i).smul_const (projection h i))]
  simp only [integral_smul_const]

theorem free_response (z : Line) (V : ι → Mat J) (cs : List Bool) :
    response z B V cs ∅ =
      diagMap h (fun i => scalarR z (h.eigenvalues i) cs) := by
  induction cs with
  | nil => simp [response,scalarR,diag_one]
  | cons c cs ih =>
    rw [response_cons,Finset.sum_empty,add_zero,ih,block_diag h,diag_mul]
    rfl

theorem free_part (D : Rule) (s : Bool) (V : ι → Mat J) (w : ℝ) :
    part D s B V ∅ w = diagMap h (fun i => scalarPart D (h.eigenvalues i) s w) := by
  rw [part,if_pos rfl,free_response h,←diag_one h,diag_smul,diag_sub,diag_smul]
  simp only [mul_one,scalarPart]

theorem free_operator (D : Rule) (V : ι → Mat J) :
    coefficient D B V ∅=diagMap h (fun i => value D (h.eigenvalues i)) := by
  simp only [coefficient,if_true,free_part h D]
  have he (s : Bool) := integrate_spectrum h
    (f:=fun i => scalarPart D (h.eigenvalues i) s) (fun i => scalar_int _ _ _)
  rw [he,he,diag_sub,diag_smul,←diag_one h,diag_smul]
  have ha (f g : J → ℂ) : diagMap h f+diagMap h g=diagMap h (fun i => f i+g i) := by
    rw [diagMap,diagMap,diagMap,←diagonal_add,mul_add,add_mul]
  rw [ha]
  simp only [mul_one,scalar_value]

end UV.PairPlane.Diagonal

end

/-! Polarization of the labelled finite variations. No linearity
of a pointwise diagonalization is assumed. The resolvent recursion
is multilinear precisely because labels are distinct. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {z : Line} {B : Mat J}
    {V U T : ι → Mat J} {cs : List Bool} {S : Finset ι}

theorem response_local (he : ∀ i∈S,V i=U i) :
    response z B V cs S=response z B U cs S := by
  induction cs,S using jet_induct with
  | start => simp only [response.eq_1]
  | stepper c cs S ih jf =>
    rw [response_cons,response_cons z B U,ih he]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he i hi,jf i hi (fun j hj => he _ (Finset.mem_of_mem_erase hj))]

theorem response_linear {a : ι} {r : ℂ} (ha : a∈S)
    (he : T a=U a+r • V a) (ho : ∀ i,i≠a → T i=U i ∧ T i=V i) :
    response z B T cs S=response z B U cs S+r • response z B V cs S := by
  induction cs,S using jet_induct with
  | start S =>
    have h : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,ha⟩
    simp only [response.eq_1,if_neg h,smul_zero,add_zero]
  | stepper c cs S ih jf =>
    rw [response_cons,response_cons z B U,response_cons z B V,←mul_smul_comm,
      ←mul_add,ih ha,smul_add,Finset.smul_sum]
    have h (i) (hi : i∈S) :
        T i*response z B T (c::cs) (S.erase i)=U i*response z B U (c::cs) (S.erase i)+
        r • (V i*response z B V (c::cs) (S.erase i)) := by
      by_cases hia : i=a
      · subst i
        rw [he,add_mul,smul_mul_assoc]
        have hu := response_local (V:=T) (U:=U) (B:=B) (z:=z) (cs:=c::cs) (S:=S.erase a)
          (fun i hi => (ho i (Finset.ne_of_mem_erase hi)).1)
        have hv := response_local (V:=T) (U:=V) (B:=B) (z:=z) (cs:=c::cs) (S:=S.erase a)
          (fun i hi => (ho i (Finset.ne_of_mem_erase hi)).2)
        rw [←hu,←hv]
      · rw [jf i hi (Finset.mem_erase.mpr ⟨Ne.symm hia,ha⟩),mul_add,mul_smul_comm,
          ←(ho i hia).1,←(ho i hia).2]
    rw [Finset.sum_congr rfl h,Finset.sum_add_distrib]
    congr 1
    abel

theorem response_scale (c : ι → ℂ) (S : Finset ι) (cs : List Bool) :
    response z B (fun i => c i • V i) cs S=
      (∏ i∈S,c i) • response z B V cs S := by
  induction cs,S using jet_induct with
  | start S => by_cases h : S=∅ <;> simp [response.eq_1,h]
  | stepper b cs S ih jf =>
    rw [response_cons,response_cons z B V,ih,←mul_smul_comm,smul_add,Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jf i hi,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.mul_prod_erase _ _ hi]

end UV.PairPlane.Diagonal

end

/-! An arbitrary complex Fourier direction splits into two real
Hermitian directions at the same background. This permits
individual traveling waves as well as paired standing waves. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    {V U T : ι → Mat J} {S : Finset ι}

def cosPart (A : Mat J) := (1/2:ℂ) • (A+star A)
def sinPart (A : Mat J) := (-Complex.I/2) • (A-star A)

omit [Fintype J] [DecidableEq J] in
theorem cos_hermitian (A : Mat J) : IsHermitian (cosPart A) := by
  change star (cosPart A)=_
  simp only [cosPart,star_smul,star_add,star_star,Complex.star_def,map_div₀,map_one,map_ofNat]
  rw [add_comm]

omit [Fintype J] [DecidableEq J] in
theorem sin_hermitian (A : Mat J) : IsHermitian (sinPart A) := by
  change star (sinPart A)=_
  rw [sinPart,star_smul,star_sub,star_star,Complex.star_def,map_div₀,map_neg,conj_I,
    map_ofNat,neg_neg,neg_div,neg_smul,←smul_neg,neg_sub]

omit [Fintype J] [DecidableEq J] in
theorem polar_decompose (A : Mat J) : A=cosPart A+Complex.I • sinPart A := by
  rw [cosPart,sinPart,smul_smul,show Complex.I*(-Complex.I/2)=(1/2:ℂ) by
    rw [←mul_div_assoc,mul_neg,I_mul_I,neg_neg],←smul_add,show A+star A+(A-star A)=A+A by abel,
    ←two_smul ℂ,smul_smul]
  norm_num

variable [Nonempty J] (D : Rule) (h : IsHermitian B)
include h

theorem coefficient_linear {a : ι} {r : ℂ} (ha : a∈S)
    (he : T a=U a+r • V a) (ho : ∀ i,i≠a → T i=U i ∧ T i=V i) :
    coefficient D B T S=coefficient D B U S+r • coefficient D B V S := by
  have hs : S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,ha⟩
  have eq (s : Bool) : (∫ w,part D s B T S w)=(∫ w,part D s B U S w)+
      r • (∫ w,part D s B V S w) := by
    rw [←integral_smul,←integral_add (part_int D h U S s) (show Integrable (fun w => r • part D s B V S w) from (part_int D h V S s).smul r)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [part,if_neg hs,sub_zero,response_linear ha he ho,smul_add]
    rw [smul_comm]
  simp only [coefficient,if_neg hs,zero_add,eq]
  rw [add_sub_add_comm,←smul_sub,smul_add,smul_comm]

theorem polarization {a : ι} (ha : a∈S) :
    coefficient D B V S=coefficient D B (Function.update V a (cosPart (V a))) S+
      Complex.I • coefficient D B (Function.update V a (sinPart (V a))) S := by
  exact coefficient_linear D h ha (by
    rw [Function.update_self,Function.update_self,←polar_decompose])
    (fun i hi => by simp [Function.update_of_ne hi])

omit h [Nonempty J] in
theorem coefficient_scale (c : ι → ℂ) (hs : S≠∅) :
    coefficient D B (fun i => c i • V i) S=(∏ i∈S,c i) • coefficient D B V S := by
  have eq (s) (w) : part D s B (fun i => c i • V i) S w=(∏ i∈S,c i) • part D s B V S w := by
    simp only [part,if_neg hs,sub_zero,response_scale]
    rw [smul_comm]
  simp only [coefficient,if_neg hs,zero_add,eq,integral_smul]
  rw [←smul_sub,smul_comm]

end UV.PairPlane.Diagonal

end

/-! A finite set of Fourier modes with its four-component spin
fiber. Both the free symbol and each Fourier source act on the
same Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
open Classical
variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Grid (K : Type) := Mat (K × Fin 4)

def slot (A : Grid K) (i j : K) := Matrix.of (fun a b : Fin 4 => A (i,a) (j,b))

def grid (p : K → Momentum) : Grid K :=
  Matrix.of fun i j => if i.1=j.1 then diracSlash (p i.1) i.2 j.2 else 0

def vertex (p : K → Momentum) (q u : Momentum) : Grid K :=
  Matrix.of fun i j => if p j.1=p i.1+q then diracSlash u i.2 j.2 else 0

omit [Fintype K] in
theorem grid_hermitian (p : K → Momentum) : IsHermitian (grid p) := by
  change (grid p)ᴴ=grid p
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.conjTranspose_apply,grid,of_apply]
  by_cases h : i=j
  · subst j
    simp only [if_true]
    exact congrFun (congrFun (slash_star (p i)) a) b
  · simp only [if_neg h,if_neg (Ne.symm h),star_zero]

omit [Fintype K] in
theorem slot_one (i j : K) :
    slot (1 : Grid K) i j=if i=j then 1 else 0 := by
  ext a b
  by_cases h : i=j
  · subst j;simp [slot,Matrix.one_apply]
  · simp [slot,h]

omit [Fintype K] in
theorem slot_const (p : K → Momentum) (z : Line) (i j : K) :
    slot (blockGap z (grid p)) i j=if i=j then gap z (p i) else 0 := by
  ext a b
  by_cases h : i=j
  · subst j;simp [slot,blockGap,grid,gap,Matrix.one_apply]
  · simp [slot,blockGap,grid,h]

omit [Fintype K] [DecidableEq K] in
theorem slot_vertex (p : K → Momentum) (q u : Momentum) (i j : K) :
    slot (vertex p q u) i j=if p j=p i+q then diracSlash u else 0 := by
  by_cases h : p j=p i+q <;> ext a b <;> simp [slot,vertex,h]

omit [DecidableEq K] in
theorem slot_mul (A B : Grid K) (i j : K) :
    slot (A*B) i j=∑ k,slot A i k*slot B k j := by
  ext a b
  simp only [Matrix.sum_apply,slot,of_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem apply_gap (p : K → Momentum) (z : Line) (A : Grid K) (i j : K) :
    slot (blockGap z (grid p)*A) i j=gap z (p i)*slot A i j := by
  simp [slot_mul,slot_const,ite_mul]

theorem apply_vertex {p : K → Momentum} (hp : Function.Injective p)
    (q u : Momentum) (A : Grid K) {i l : K} (j : K) (h : p l=p i+q) :
    slot (vertex p q u*A) i j=diracSlash u*slot A l j := by
  simp [slot_mul,slot_vertex,←h,hp.eq_iff,ite_mul]

end UV.PairPlane.Diagonal

end

/-! The required Fourier sector contains the subset sums, with
no assumption of generic transfers. This finite sector always
exists, including when several routes coincide. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
variable {K ι : Type} [DecidableEq ι] {p : K → Momentum} {q : ι → Momentum}
    {S : Finset ι} {i : K}

def Contains (p : K → Momentum) (q : ι → Momentum) (i : K) (S : Finset ι) :=
  ∀ T⊆S, ∃ j,p j=p i+∑ a∈T,q a

omit [DecidableEq ι] in
theorem sector_exists (k : Momentum) (q : ι → Momentum) (S : Finset ι) :
    ∃ P : Finset Momentum,∃ i : P,i.val=k ∧ Contains (fun j : P => j.val) q i S := by
  let P := S.powerset.image (fun T => k+∑ a∈T,q a)
  have h (T : Finset ι) (ht : T⊆S) : k+(∑ a∈T,q a)∈P :=
    Finset.mem_image.mpr ⟨T,Finset.mem_powerset.mpr ht,rfl⟩
  have hk : k∈P := by simpa using h ∅ (Finset.empty_subset S)
  exact ⟨P,⟨k,hk⟩,rfl,fun T ht => ⟨⟨_,h T ht⟩,rfl⟩⟩

omit [DecidableEq ι] in
theorem next_site (h : Contains p q i S) {a : ι} (ha : a∈S) :
    ∃ l,p l=p i+q a := by
  simpa using h {a} (Finset.singleton_subset_iff.mpr ha)

theorem rest_sites (h : Contains p q i S) {a : ι} (ha : a∈S) {l : K}
    (he : p l=p i+q a) : Contains p q l (S.erase a) := by
  intro T ht
  have hn : a∉T := fun h' => Finset.notMem_erase a S (ht h')
  obtain ⟨j,hj⟩ := h (insert a T) (Finset.insert_subset ha
    (ht.trans (Finset.erase_subset _ _)))
  rw [Finset.sum_insert hn,← add_assoc,←he] at hj
  exact ⟨j,hj⟩

variable [Fintype K]
open scoped Matrix.Norms.L2Operator

def project (i j : K) : Grid K →L[ℂ] Spin :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => slot A i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

theorem project_eq (A : Grid K) (i j : K) : project i j A=slot A i j := rfl

end UV.PairPlane.Diagonal

end

/-! Each finite response has exactly the original total transfer.
On every sufficiently large section the selected spin block is
the unrooted jet of the full packet. No convergence of truncated
matrix products is required. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    (z : Line) (u q : ι → Momentum) {p : K → Momentum} (hp : Function.Injective p)

def waves (p : K → Momentum) (u q : ι → Momentum) (a : ι) := vertex p (q a) (u a)

include hp
theorem identify (cs : List Bool) (S : Finset ι) (i j : K)
    (hs : Contains p q i S) :
    slot (response z (grid p) (waves p u q) cs S) i j=
      if p j=p i+∑ a∈S,q a then jet z u q ∅ cs S (p i) else 0 := by
  induction cs,S using jet_induct generalizing i with
  | start S =>
    by_cases h : S=∅
    · simp only [h,jet.eq_1,response.eq_1,if_true,slot_one,Finset.sum_empty,add_zero,
        hp.eq_iff,eq_comm (a:=i) (b:=j)]
    · simp only [jet.eq_1,response.eq_1,if_neg h,ite_self];rfl
  | stepper c cs S ih jf =>
    let V := waves p u q
    let w := chooseLine z c
    have hclear : blockGap w (grid p)*response z (grid p) V (c::cs) S =
        response z (grid p) V cs S+∑ a∈S,V a*response z (grid p) V (c::cs) (S.erase a) := by
      rw [response_cons,←mul_assoc,block_id (grid_hermitian p),one_mul]
    have he := congrArg (project i j) hclear
    simp only [map_add,map_sum,project_eq,V,apply_gap,ih i hs] at he
    have hx (a : ι) (ha : a∈S) :
        slot (waves p u q a*response z (grid p) (waves p u q) (c::cs) (S.erase a)) i j=
        if p j=p i+∑ b∈S,q b then diracSlash (u a) *
          walk ∅ q a (jet z u q ∅ (c::cs) (S.erase a)) (p i) else 0 := by
      obtain ⟨l,hl⟩ := next_site hs ha
      rw [waves,apply_vertex hp _ _ _ j hl,jf a ha l (rest_sites hs ha hl),hl,
        add_assoc,Finset.add_sum_erase S q ha,empty_walk _ _ _ (Finset.notMem_empty a),
        mul_ite,mul_zero]
    rw [Finset.sum_congr rfl hx,Finset.sum_ite_irrel,Finset.sum_const_zero] at he
    apply_fun (fun A => gap w (p i)*A) using
      Function.LeftInverse.injective (g:=fun A => kernel w (p i)*A)
        (by intro A;dsimp;rw [←mul_assoc,kernel_gap,one_mul])
    dsimp only
    rw [he]
    split
    · exact (step z u q ∅ c cs S (p i)).symm
    · simp

end UV.PairPlane.Diagonal

end

/-! The selected Fourier coefficient stabilizes exactly on each
sufficiently large section. For a physical plane of transfer Q,
the row-to-column increment in these formulas is q = −Q.
Original momentum conservation is imposed before rooting. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    (D : Rule) (u q : ι → Momentum) {S : Finset ι} (hS : S≠∅)

def lineTerm (S : Finset ι) (k : Momentum) (s : Bool) (w : ℝ) :=
  mult D (rim w s) • jet (w,s) u q ∅ (profile D) S k

def rowValue (S : Finset ι) (k : Momentum) :=
  denomC⁻¹ • ((∫ w,lineTerm D u q S k false w)-(∫ w,lineTerm D u q S k true w))

include hS
theorem project_term {p : K → Momentum} (hp : Function.Injective p) {i j : K}
    (hc : Contains p q i S) (he : p j=p i+∑ a∈S,q a) (s : Bool) (w : ℝ) :
    project i j (part D s (grid p) (waves p u q) S w)=lineTerm D u q S (p i) s w := by
  rw [part,if_neg hS,sub_zero,map_smul,project_eq,identify (w,s) u q hp _ S i j hc,
    if_pos he,lineTerm]

theorem transport {p : K → Momentum} (hp : Function.Injective p) {i j : K}
    (hc : Contains p q i S) (he : p j=p i+∑ a∈S,q a) :
    slot (coefficient D (grid p) (waves p u q) S) i j=rowValue D u q S (p i) := by
  letI : Nonempty K := ⟨i⟩
  have h (s) := part_int D (grid_hermitian p) (waves p u q) S s
  rw [←project_eq,coefficient,if_neg hS,zero_add,map_smul,map_sub,
    ← (project i j).integral_comp_comm (h false),← (project i j).integral_comp_comm (h true)]
  simp_rw [project_term D u q hS hp hc he]
  rfl

theorem diagonal_term {p : K → Momentum} (hp : Function.Injective p) (i : K)
    (hc : Contains p q i S) (he : ∑ a∈S,q a=0) :
    slot (coefficient D (grid p) (waves p u q) S) i i=rowValue D u q S (p i) :=
  transport D u q hS hp hc (by rw [he,add_zero])

theorem term_int (k : Momentum) (s : Bool) : Integrable (lineTerm D u q S k s) := by
  obtain ⟨P,i,hi,hc⟩ := sector_exists k q S
  obtain ⟨j,hj⟩ := hc S (Finset.Subset.refl S)
  letI : Nonempty P := ⟨i⟩
  have h := part_int D (grid_hermitian (fun i : P => i.val)) (waves (fun i : P => i.val) u q) S s
  refine ((project i j).integrable_comp h).congr (ae_of_all _ fun w => ?_)
  rw [←hi]
  exact project_term D u q hS Subtype.val_injective hc hj s w

end UV.PairPlane.Diagonal

end

/-! The resulting differentiated closed operator at every base
point is the heat of the full square. The second-order contact is
already present in this square. No vertex is assigned separately. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

theorem heat_zero {B : Mat J} (h : IsHermitian B) (V : ι → Mat J) :
    coefficient .closed B V ∅=NormedSpace.exp ℂ (-(B*B)) := by
  have he : -(B*B)=(rotation h).val*
      diagonal (fun i => -((h.eigenvalues i:ℂ)^2))*((rotation h)⁻¹).val := by
    have hg : B*B=diagMap h (fun i => (h.eigenvalues i:ℂ)^2) := by
      simpa only [←sq,←diag_matrix] using
        diag_mul h (fun i => (h.eigenvalues i:ℂ)) (fun i => (h.eigenvalues i:ℂ))
    rw [hg,diagMap,←Matrix.diagonal_neg,mul_neg,neg_mul]
  rw [free_operator h,he,NormedSpace.exp_units_conj,Matrix.exp_diagonal,diagMap]
  congr 3
  funext i
  simp only [Pi.coe_exp,value,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.exp_eq_exp_ℂ]

theorem contact_square (D U V : Mat J) :
    HasDerivAt (fun t : ℝ =>
      deriv (fun r : ℝ => (D+t • U+r • V)*(D+t • U+r • V)) 0)
      (U*V+V*U) 0 := by
  have hh (A B : Mat J) : HasDerivAt (fun s : ℝ => A+s • B) B 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A
  have hk (t : ℝ) : deriv (fun r : ℝ => (D+t • U+r • V)*(D+t • U+r • V)) 0 =
      V*(D+t • U)+(D+t • U)*V := by
    simpa using ((hh (D+t • U) V).fun_mul (hh (D+t • U) V)).deriv
  simp_rw [hk]
  rw [add_comm (U*V)]
  exact ((hh D U).const_mul V).fun_add ((hh D U).mul_const V)

end UV.PairPlane.Diagonal

end

/-! There is no independent charged circulation on an open chain.
For any positive number of insertions the first two Dirac
resolvents provide the spectral integral uniformly in all transfers. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {u : ι → Momentum} (hu : ∀ i,‖u i‖≤1)
    (q : ι → Momentum) (z : Line)
def opened (z : Line) (u q : ι → Momentum) (S : Finset ι) (k : Momentum) :=
  jet z u q ∅ [false] S k

theorem open_nil (k : Momentum) :
    opened z u q ∅ k=kernel z k := by
  rw [opened,jet_cons]
  simp [jet.eq_1,chooseLine]

theorem open_step {S : Finset ι} (hs : S≠∅) (k : Momentum) :
    opened z u q S k=kernel z k * ∑ i∈S,diracSlash (u i)*opened z u q (S.erase i) (k+q i) := by
  rw [opened,jet_cons]
  simp only [jet.eq_1,if_neg hs,zero_add,walk,Finset.notMem_empty,if_false,opened]
  rfl

def chainCost (n : ℕ) := (2:ℝ)^n*n.factorial
theorem chain_cost_pos (n : ℕ) : 0≤chainCost n := by unfold chainCost;positivity

theorem chain_succ (n : ℕ) :
    2*((n+1:ℝ)*chainCost n)=chainCost (n+1) := by
  rw [chainCost,chainCost,pow_succ,Nat.factorial_succ]
  push_cast
  ring

include hu
theorem open_one (S : Finset ι) (k : Momentum) :
    ‖opened z u q S k‖≤‖kernel z k‖*chainCost S.card := by
  revert k
  refine Finset.strongInductionOn S ?_
  intro S ih k
  by_cases hs : S=∅
  · simp [hs,open_nil,chainCost]
  rw [open_step q z hs]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i∈S, 2*chainCost (S.card-1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      apply (norm_mul_le _ _).trans
      rw [slash_norm]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans
      apply (ih _ (Finset.erase_ssubset hi) _).trans
      rw [Finset.card_erase_of_mem hi]
      exact mul_le_mul_of_nonneg_right (kernel_two _ _) (chain_cost_pos _)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
      have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [he,Nat.succ_sub_one,Nat.cast_succ,chain_succ]

theorem open_two {S : Finset ι} (hs : S≠∅) (k : Momentum) :
    ‖opened z u q S k‖≤∑ i∈S,
      (envelope z.1 k*envelope z.1 (k+q i))*chainCost (S.card-1) := by
  rw [open_step q z hs]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (kernel_bound _ _) (norm_sum_le _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (kernel_bound _ _))).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (kernel_bound _ _))
  apply (norm_mul_le _ _).trans
  rw [slash_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans
  apply (open_one hu q z _ _).trans
  rw [Finset.card_erase_of_mem hi]
  exact mul_le_mul_of_nonneg_right (kernel_bound _ _) (chain_cost_pos _)

end UV.PairPlane.Diagonal

end

/-! The bound is independent of every photon transfer, the external
momentum, and the size of the finite section. The source-independent
term is excluded, just as in a marked open graph. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι]

def twice (k : Momentum) (w : ℝ) :=
  2*((1+(w-‖k‖)^2)⁻¹+(1+(w- -‖k‖)^2)⁻¹)

theorem square_cover (k : Momentum) (w : ℝ) :
    envelope w k ^2≤ twice k w := by
  rw [envelope,twice,←ray_sq,←ray_sq]
  nlinarith [sq_nonneg (ray (w-‖k‖)-ray (w- -‖k‖))]

theorem cover_pair (k p : Momentum) (w : ℝ) :
    envelope w k * envelope w p≤twice k w+twice p w := by
  nlinarith [sq_nonneg (envelope w k-envelope w p),square_cover k w,square_cover p w,
    sq_nonneg (envelope w k),sq_nonneg (envelope w p)]

theorem cover_mass (k : Momentum) :
    Integrable (twice k) ∧ (∫ w,twice k w)=4*Real.pi := by
  let f := fun w : ℝ => (1+w^2)⁻¹
  have hi : Integrable f := Integrable.of_integral_ne_zero
    (integral_univ_inv_one_add_sq.trans_ne Real.pi_ne_zero)
  have h := (hi.comp_sub_right ‖k‖).add (hi.comp_sub_right (-‖k‖))
  refine ⟨h.const_mul _,?_⟩
  rw [twice_def,integral_const_mul,
    integral_add (hi.comp_sub_right _) (hi.comp_sub_right _),
    integral_sub_right_eq_self f,integral_sub_right_eq_self f]
  change 2*((∫ w : ℝ,(1+w^2)⁻¹)+(∫ w : ℝ,(1+w^2)⁻¹))=_
  rw [integral_univ_inv_one_add_sq]
  ring
where
  twice_def : twice k = fun w => 2*((1+(w-‖k‖)^2)⁻¹+(1+(w- -‖k‖)^2)⁻¹) := rfl

theorem chain_uniform {f : ℂ → ℂ} (hf : Frame f) {S : Finset ι} (hs : S≠∅) :
    ∃ C : ℝ,0≤C ∧ ∀ u : ι → Momentum,(∀ i,‖u i‖≤1) → ∀ q k s,
    (∫ w,‖lineTerm (.charged f hf) u q S k s w‖)≤C := by
  obtain ⟨A,hA⟩ := hf.2
  have hn := (norm_nonneg _).trans (hA _ (rim_mem 0 false))
  let B := chainCost (S.card-1)
  have hb : 0≤B := chain_cost_pos _
  refine ⟨A*(S.card*(8*Real.pi*B)),by positivity,fun u hu q k s => ?_⟩
  let g := fun i w => (twice k w+twice (k+q i) w)*B
  have hi (i : ι) : Integrable (g i) :=
    ((cover_mass k).1.add (cover_mass (k+q i)).1).mul_const _
  have ht := (integrable_finset_sum S (fun i _ => hi i)).const_mul A
  apply le_trans (integral_mono (term_int (.charged f hf) u q hs k s).norm ht ?_) ?_
  swap
  · rw [integral_const_mul,integral_finset_sum S (fun i _ => hi i)]
    have he (i) : (∫ w,g i w)=8*Real.pi*B := by
      unfold g
      rw [integral_mul_const,integral_add (cover_mass _).1 (cover_mass _).1,
        (cover_mass _).2,(cover_mass _).2]
      ring
    simp only [he,Finset.sum_const,nsmul_eq_mul,le_refl]
  intro w
  change ‖lineTerm (.charged f hf) u q S k s w‖ ≤ A * ∑ i∈S,g i w
  rw [lineTerm,norm_smul]
  apply (mul_le_mul_of_nonneg_right (hA _ (rim_mem w s)) (norm_nonneg _)).trans
  refine mul_le_mul_of_nonneg_left ((open_two hu q (w,s) hs k).trans
    (Finset.sum_le_sum ?_)) hn
  intro i _
  exact mul_le_mul_of_nonneg_right (cover_pair _ _ _) hb

end UV.PairPlane.Diagonal

end

/-! On the positive-real-part domain the two-record resolvent
admits a direct holomorphic estimate. No complex extension of
the original probability measure is needed. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Metric
variable {z : ℂ} {L : ℝ}

theorem right_dist {v d : ℝ} (hv : 0<v) (hz : d≤z.re) :
    d≤‖z+(v:ℂ)‖ := by
  have h := Complex.re_le_norm (z+(v:ℂ))
  rw [add_re,ofReal_re] at h
  linarith

theorem right_cost (d : ℕ) (hL : 0<L) {a : ℝ} (ha : 0<a) (hz : a≤z.re) :
    Integrable (resolvent d L z) dt ∧ ‖PhiC d L z‖ ≤ mass d L/a := by
  have hm : ∀ᵐ v ∂dt,‖resolvent d L z v‖ ≤ b d L v/a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [resolvent,norm_div,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1]
    exact div_le_div_of_nonneg_left (b_range d L v).1 ha (right_dist hv hz)
  have hi := (b_int d hL).integrable.div_const a
  refine ⟨hi.mono' (by apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop) hm,?_⟩
  rw [PhiC,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
  have he := norm_integral_le_of_norm_le hi hm
  rw [integral_div,b_mass d hL] at he
  exact he

theorem right_diff (d : ℕ) (hL : 0<L) (hz : 0<z.re) :
    DifferentiableAt ℂ (PhiC d L) z := by
  let g (y : ℂ) (v : ℝ) := -(b d L v:ℂ)/(y+(v:ℂ))^2
  have hx := half_pos hz
  have hdist {v : ℝ} (hv : 0<v) {y : ℂ} (hy : y∈ball z (z.re/2)) :
      z.re/2 ≤ ‖y+(v:ℂ)‖ := by
    apply right_dist hv
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    have h := Complex.re_le_norm (z-y)
    rw [sub_re] at h
    linarith
  have hd : HasDerivAt (fun y => ∫ v,resolvent d L y v ∂dt)
      (∫ v,g z v ∂dt) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=resolvent d L) (F':=g) hx (.of_forall fun _ => by
        apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop)
      (right_cost d hL hz le_rfl).1 (by
        apply Measurable.aestronglyMeasurable;unfold g;fun_prop) ?_
      ((b_int d hL).integrable.div_const ((z.re/2)^2)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro y hy
      unfold g
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1,norm_pow]
      exact div_le_div_of_nonneg_left (b_range d L v).1 (by positivity)
        (pow_le_pow_left₀ hx.le (hdist hv hy) _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro y hy
    have hn := norm_pos_iff.mp (hx.trans_le (hdist hv hy))
    simpa only [g,resolvent,zero_mul,mul_one,zero_sub] using
      (hasDerivAt_const y (b d L v:ℂ)).div ((hasDerivAt_id' y).add_const (v:ℂ)) hn
  exact hd.differentiableAt.const_mul _

end UV.PairPlane.Diagonal

end

/-! Dimensionless spectral variable z, with physical mass m = 2a.
The open symbol is exactly L(m−i a z)F(m²+(a z)²). The same
positive mass that opens the gap controls both strip boundaries. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {a L : ℝ} {z : ℂ}

def squareMass (a : ℝ) (z : ℂ) := (a:ℂ)^2*(4+z^2)
def openNumerator (a : ℝ) (z : ℂ) := (a:ℂ)*(2-Complex.I*z)
def openSymbol (d : ℕ) (L a : ℝ) (z : ℂ) :=
  (L:ℂ)*openNumerator a z*F d L (squareMass a z)

theorem square_re (a : ℝ) (z : ℂ) :
    (squareMass a z).re=a^2*(4+z.re^2-z.im^2) := by
  simp [squareMass,pow_two]
  ring_nf
  simp

theorem square_pos (a : ℝ) (hz : z∈band) : a^2≤(squareMass a z).re := by
  have hh : |z.im|≤1 := hz
  rw [square_re]
  exact le_mul_of_one_le_right (sq_nonneg _) (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2])

theorem numerator_at (a : ℝ) (z : ℂ) :
    ‖openNumerator a z‖^2=a^2*((2+z.im)^2+z.re^2) := by
  rw [openNumerator,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im]
  norm_num
  ring_nf
  simp

theorem numerator_le (a : ℝ) (hz : z∈band) :
    ‖openNumerator a z‖^2≤ 2^2*‖squareMass a z‖ := by
  have hh : |z.im|≤1 := hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
  rw [numerator_at,square_re,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2]) (sq_nonneg _)

theorem root_norm {w : ℂ} (hw : w≠0) : ‖Complex.exp (Complex.log w/2)‖^2=‖w‖ := by
  rw [← norm_pow,sq,← Complex.exp_add,add_halves,Complex.exp_log hw]

theorem open_frame (d : ℕ) (hL : 0<L) (ha : 0<a) : Frame (openSymbol d L a) := by
  have hp {z} (hz : z∈band) := (sq_pos_of_pos ha).trans_le (square_pos a hz)
  refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_,L*2*Real.exp (mass d L/a^2),?_⟩
  · have hc : DifferentiableAt ℂ (squareMass a) z := by unfold squareMass;fun_prop
    have hf : DifferentiableAt ℂ (F d L) (squareMass a z) := by
      have hl := Complex.differentiableAt_log (Or.inl (hp hz))
      exact (right_diff d hL (hp hz)).cexp.div ((hl.div_const 2).cexp) (Complex.exp_ne_zero _)
    exact DifferentiableAt.mul (by unfold openNumerator;fun_prop) (hf.comp z hc)
  intro z hz
  have hn := norm_pos_iff.mp ((hp hz).trans_le (Complex.re_le_norm _))
  have hs : ‖openNumerator a z‖≤2*‖Complex.exp (Complex.log (squareMass a z)/2)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,root_norm hn]
    exact numerator_le a hz
  have he := (Complex.re_le_norm _).trans (right_cost d hL (sq_pos_of_pos ha) (square_pos a hz)).2
  rw [openSymbol,F,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le,norm_div,
    norm_exp]
  have hx : 0<‖Complex.exp (Complex.log (squareMass a z)/2)‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  rw [←mul_div_assoc,div_le_iff₀ hx]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hL.le)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity))
  exact le_of_eq (by ring)

end UV.PairPlane.Diagonal

end

/-! The open symbol really is the inverse of the specified charged
bilinear. The scalar logarithm determining the even response is
evaluated on the very same spectrum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {a L : ℝ}

def physicalSquare (a p : ℝ) := (2*a)^2+(a*p)^2
def signedDirac (a p : ℝ) := (2*(a:ℂ))+Complex.I*((a:ℂ)*p)

def kinetic (d : ℕ) (L a p : ℝ) :=
  (L:ℂ)⁻¹*(signedDirac a p/Complex.exp (Complex.log (physicalSquare a p:ℂ)/2))*
    Complex.exp (-PhiC d L (physicalSquare a p))

theorem square_real (a p : ℝ) : squareMass a p=(physicalSquare a p:ℂ) := by
  rw [squareMass,physicalSquare]
  push_cast
  ring

theorem pair_value (a p : ℝ) : signedDirac a p*openNumerator a p=(physicalSquare a p:ℂ) := by
  rw [signedDirac,openNumerator,physicalSquare]
  push_cast
  ring_nf
  simp [I_sq]

theorem positive_mass (ha : 0<a) (p : ℝ) : 0<physicalSquare a p := by
  unfold physicalSquare;positivity

theorem inverse_exact (d : ℕ) (hL : 0<L) (ha : 0<a) (p : ℝ) :
    kinetic d L a p*openSymbol d L a p=1 := by
  have hx : (physicalSquare a p:ℂ)≠0 := by exact_mod_cast (positive_mass ha p).ne'
  have hl : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  rw [kinetic,openSymbol,F,square_real,Complex.exp_neg]
  have hp : Complex.exp (Complex.log (physicalSquare a p:ℂ)/2)^2=(physicalSquare a p:ℂ) := by
    rw [sq,←Complex.exp_add,add_halves,Complex.exp_log hx]
  have h₁ := Complex.exp_ne_zero (Complex.log (physicalSquare a p:ℂ)/2)
  have h₂ := Complex.exp_ne_zero (PhiC d L (physicalSquare a p))
  field_simp
  linear_combination pair_value a p - hp

theorem signed_norm (a p : ℝ) : ‖signedDirac a p‖^2=physicalSquare a p := by
  rw [←normSq_eq_norm_sq,Complex.normSq_apply]
  simp [signedDirac,physicalSquare,pow_two]

theorem bare_log (d : ℕ) (hL : 0<L) (ha : 0<a) (p : ℝ) :
    Real.log ‖kinetic d L a p‖= -Real.log L-Phi d L (physicalSquare a p) := by
  have hx : (physicalSquare a p:ℂ)≠0 := by exact_mod_cast (positive_mass ha p).ne'
  have he : ‖signedDirac a p‖=‖Complex.exp (Complex.log (physicalSquare a p:ℂ)/2)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [root_norm hx,Complex.norm_real,Real.norm_of_nonneg (positive_mass ha p).le,signed_norm]
  rw [kinetic,norm_mul,norm_mul,norm_inv,norm_div,he,div_self
      (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),mul_one,Complex.norm_real,
    Real.norm_of_nonneg hL.le,norm_exp,PhiC_real,neg_re,ofReal_re,
    Real.log_mul (inv_ne_zero hL.ne') (Real.exp_pos _).ne',Real.log_inv,Real.log_exp]
  ring

variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

theorem inverse_operator {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (d : ℕ) (hL : 0<L) (ha : 0<a) :
    diagMap h (fun i => kinetic d L a (h.eigenvalues i)) *
      coefficient (.charged _ (open_frame d hL ha)) B V ∅=1 := by
  rw [free_operator h,diag_mul]
  simp only [value,inverse_exact d hL ha,diag_one]

end UV.PairPlane.Diagonal

end

/-! Absolute estimates before any integrations, together with
continuity after the charged variables have been integrated.
Uniform refers to the full norm integral over all of these variables. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
scoped instance spinMeasurable : MeasurableSpace Spin := borel Spin
scoped instance spinBorel : BorelSpace Spin := ⟨rfl⟩

variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} {F G : X → Ω → Spin}

def Uniform (ν : Measure Ω) (F : X → Ω → Spin) : Prop :=
  Measurable (Function.uncurry F) ∧
    (∃ C : ℝ,0≤C ∧ ∀ x,Integrable (F x) ν ∧ (∫ y,‖F x y‖ ∂ν) ≤ C) ∧
    Continuous (fun x => ∫ y,F x y ∂ν)

theorem fiber_int (h : Uniform ν F) (x : X) : Integrable (F x) ν := by
  obtain ⟨_,_,b⟩ := h.2.1
  exact (b x).1

theorem fiber_sub (hF : Uniform ν F) (hG : Uniform ν G) :
    Uniform ν (fun x y => F x y-G x y) := by
  obtain ⟨A,ha,fa⟩ := hF.2.1
  obtain ⟨B,hb,fb⟩ := hG.2.1
  refine ⟨hF.1.sub hG.1,⟨A+B,add_nonneg ha hb,fun x => ?_⟩,?_⟩
  · have hi := (fa x).1.sub (fb x).1
    refine ⟨hi,?_⟩
    apply (integral_mono hi.norm ((fa x).1.norm.add (fb x).1.norm)
      (fun y => norm_sub_le _ _)).trans
    simp only [Pi.add_apply]
    rw [integral_add (fa x).1.norm (fb x).1.norm]
    exact add_le_add (fa x).2 (fb x).2
  · have he (x) : (∫ y,F x y-G x y ∂ν)=(∫ y,F x y ∂ν)-(∫ y,G x y ∂ν) :=
      integral_sub (fa x).1 (fb x).1
    simp_rw [he]
    exact hF.2.2.sub hG.2.2

theorem fiber_pull {P : Type} [TopologicalSpace P] [MeasurableSpace P] {T : P → X}
    (h : Uniform ν F) (hm : Measurable T) (ht : Continuous T) :
    Uniform ν (fun p => F (T p)) := by
  obtain ⟨A,ha,hb⟩ := h.2.1
  exact ⟨h.1.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    ⟨A,ha,fun p => hb (T p)⟩,h.2.2.comp ht⟩

theorem fiber_word [SecondCountableTopology X] [BorelSpace X]
    {H : Symbol X} (h : Word X 5 H) : Uniform volume H :=
  ⟨(smooth h).measurable,uniform_word h,word_cont h⟩

theorem fiber_const (h : Uniform ν F) (a : ℂ) :
    Uniform ν (fun x y => a • F x y) := by
  obtain ⟨A,ha,fa⟩ := h.2.1
  refine ⟨(show Measurable (fun _ : X × Ω => a) from measurable_const).smul h.1,⟨‖a‖*A,by positivity,fun x => ?_⟩,?_⟩
  · refine ⟨(fa x).1.smul a,?_⟩
    simp_rw [norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (fa x).2 (norm_nonneg _)
  · simp_rw [integral_smul]
    exact continuous_const.smul h.2.2

end UV.PairPlane.Diagonal

end

/-! Adjoin an independent integrable variable before the absolute
value is integrated. This is used twice, for the spectral parameter
and for proper time. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν] {F : X × ℝ → Ω → Spin}
    {w : ℝ → ℂ} {μ : Measure ℝ}

def layer (w : ℝ → ℂ) (F : X × ℝ → Ω → Spin) (x : X) (p : ℝ × Ω) :=
  w p.1 • F (x,p.1) p.2

omit [SFinite ν] [SecondCountableTopology X] [BorelSpace X] in
theorem layer_meas (h : Uniform ν F) (hw : Measurable w) :
    Measurable (Function.uncurry (layer w F)) := by
  have hm : Measurable (fun p : X × ℝ × Ω => ((p.1,p.2.1),p.2.2)) := by fun_prop
  exact (hw.comp (measurable_fst.comp measurable_snd)).smul (h.1.comp hm)

variable [SFinite μ]

omit [SecondCountableTopology X] [BorelSpace X] in
theorem layer_bound (h : Uniform ν F) (hw : Measurable w) (hi : Integrable w μ) :
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (layer w F x) (μ.prod ν) ∧
      (∫ p,‖layer w F x p‖ ∂μ.prod ν)≤C := by
  obtain ⟨A,ha,fa⟩ := h.2.1
  refine ⟨∫ t,‖w t‖*A ∂μ,integral_nonneg fun _ => by positivity,fun x => ?_⟩
  have hm : AEStronglyMeasurable (layer w F x) (μ.prod ν) :=
    ((layer_meas h hw).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hd (t) : (∫ y,‖layer w F x (t,y)‖ ∂ν)≤‖w t‖*A := by
    simp only [layer,norm_smul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (fa (x,t)).2 (norm_nonneg _)
  have ht := hi.norm.mul_const A
  have hk : Integrable (fun t => ∫ y,‖layer w F x (t,y)‖ ∂ν) μ := by
    refine ht.mono' hm.norm.integral_prod_right' (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hd t
  have hj := (integrable_prod_iff hm).mpr
    ⟨ae_of_all _ fun t => (fa (x,t)).1.smul (w t),hk⟩
  exact ⟨hj,(integral_prod _ hj.norm).trans_le (integral_mono hk ht hd)⟩

omit [BorelSpace X] in
theorem layer_uniform (h : Uniform ν F) (hw : Measurable w) (hi : Integrable w μ) :
    Uniform (μ.prod ν) (layer w F) := by
  have ha := layer_bound h hw hi
  refine ⟨layer_meas h hw,ha,?_⟩
  obtain ⟨_,_,hb⟩ := ha
  have he (x) : (∫ p,layer w F x p ∂μ.prod ν)=(∫ t,w t • (∫ y,F (x,t) y ∂ν) ∂μ) := by
    rw [integral_prod _ (hb x).1]
    simp only [layer,integral_smul]
  simp_rw [he]
  obtain ⟨A,_,fa⟩ := h.2.1
  refine continuous_of_dominated (bound:=fun t => ‖w t‖*A) (fun x => ?_)
    (fun x => ae_of_all _ fun t => ?_) (hi.norm.mul_const A) (ae_of_all _ fun t => ?_)
  · exact (hw.smul (h.2.2.comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)).measurable).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (fa (x,t)).2) (norm_nonneg _)
  · exact continuous_const.smul (h.2.2.comp (show Continuous (fun y : X => (y,t)) by fun_prop))

end UV.PairPlane.Diagonal

end

/-! Double integration on one heat boundary. The common spectral
parameter is an integration variable. Uniformity holds after taking
the absolute value inside both integrals. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [DecidableEq ι]
  {u v q : X → ι → Momentum} {r : X → ι → ℝ}

def multiplier (s : Bool) (w : ℝ) := weight (rim w s)
abbrev circulation := (volume (α:=ℝ)).prod (volume (α:=Momentum))

theorem multiplier_cont (s : Bool) : Continuous (multiplier s) :=
  mult_cont .closed s

theorem multiplier_int (s : Bool) : Integrable (multiplier s) := by
  refine costR_int.mono' (multiplier_cont s).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  simpa only [multiplier,rim,point_re] using weight_bound _ (rim_mem w s)

def bareSide (u q : X → ι → Momentum) (S : Finset ι) (s : Bool) (x : X)
    (p : ℝ × Momentum) := lineTerm .closed (u x) (q x) S p.2 s p.1

theorem bare_uniform (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hq : ∀ i,Continuous (fun x => q x i)) :
    Uniform circulation (bareSide u q S s) := by
  have h := jets_word (X:=X × ℝ) (u:=fun p => u p.1) (q:=fun p => q p.1)
    s continuous_snd (fun i => (hu i).comp continuous_fst) (fun _ => hn _)
    (fun i => (hq i).comp continuous_fst) ∅ packet S
  rw [packet_grade] at h
  exact layer_uniform (fiber_word h) (multiplier_cont s).measurable (multiplier_int s)

theorem rooted_side (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x w k,
      multiplier s w • jet (w,s) (u x) (fun i => r x i • v x i) S packet S k=
        (∏ i∈S,r x i) • A x (w,k) := by
  obtain ⟨B,hB,eB⟩ := normalize_jet (X:=X × ℝ) (u:=fun p => u p.1)
    (v:=fun p => v p.1) (r:=fun p => r p.1) s continuous_snd
    (fun i => (hu i).comp continuous_fst) (fun _ => hn _)
    (fun i => (hr i).comp continuous_fst) (fun i => (hv i).comp continuous_fst)
    (fun _ => hd _) S packet S (Finset.Subset.refl S)
  rw [packet_grade] at hB
  refine ⟨_,layer_uniform (fiber_word hB) (multiplier_cont s).measurable (multiplier_int s),?_⟩
  intro x w k
  have h := eB (x,w) k
  dsimp only at h
  rw [h,smul_comm]
  rfl

end UV.PairPlane.Diagonal

end

/-! Full charged-momentum equality at each point of the contour,
then on the whole contour. The root cancellation is an equality
of integrals, not an equality of the original densities. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [DecidableEq ι]
  {u v : X → ι → Momentum} {r : X → ι → ℝ}

theorem same_rim (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x,
      Integrable (fun k => ∫ w,lineTerm .closed (u x) (fun i => r x i • v x i) S k s w) ∧
      (∫ k,∫ w,lineTerm .closed (u x) (fun i => r x i • v x i) S k s w)=
        (∏ i∈S,r x i) • (∫ p,A x p ∂circulation) := by
  obtain ⟨A,hA,eA⟩ := rooted_side s S hu hn hr hv hd
  let q := fun x i => r x i • v x i
  have h := bare_uniform (q:=q) s S hu hn (fun i => (hr i).smul (hv i))
  refine ⟨A,hA,fun x => ?_⟩
  have ha : Integrable (bareSide u q S s x) (volume.prod volume) := fiber_int h x
  have hb : Integrable (A x) (volume.prod volume) := fiber_int hA x
  refine ⟨ha.integral_prod_right,?_⟩
  change (∫ k,∫ w,bareSide u q S s x (w,k))= _ • (∫ p,A x p ∂volume.prod volume)
  rw [←integral_prod_symm _ ha,integral_prod _ ha,integral_prod _ hb,←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  change (∫ k,multiplier s w • jet (w,s) (u x) (q x) ∅ packet S k)=_
  rw [integral_smul,gauge_at_root (hn x),←integral_smul,←integral_smul]
  exact integral_congr_ae (ae_of_all _ fun k => eA x w k)

theorem rooted_packet (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x,
      Integrable (rowValue .closed (u x) (fun i => r x i • v x i) S) ∧
      (∫ k,rowValue .closed (u x) (fun i => r x i • v x i) S k)=
        (∏ i∈S,r x i) • (∫ p,A x p ∂circulation) := by
  obtain ⟨A,hA,eA⟩ := same_rim false S hu hn hr hv hd
  obtain ⟨B,hB,eB⟩ := same_rim true S hu hn hr hv hd
  refine ⟨_,fiber_const (fiber_sub hA hB) denomC⁻¹,fun x => ?_⟩
  refine ⟨((eA x).1.sub (eB x).1).smul denomC⁻¹,?_⟩
  unfold rowValue
  rw [integral_smul,integral_sub (eA x).1 (eB x).1,
    (eA x).2,(eB x).2,←smul_sub,integral_smul,
    integral_sub (fiber_int hA x) (fiber_int hB x),smul_comm]

end UV.PairPlane.Diagonal

end

/-! Dimensionless charged momentum k = √t p. Transfer coordinates
are signed lengths times unit vectors, so the same normalized
kernel works at zero length in any prescribed direction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Axis := SectorPlane.UnitVector Momentum
scoped instance axes_countable : SecondCountableTopology Axis := by
  exact TopologicalSpace.secondCountableTopology_induced Axis Momentum (fun u => u.val)

abbrev Data (ι : Type) := (ι → Axis) × (ι → Axis) × (ι → ℝ)
scoped instance data_countable : SecondCountableTopology (Data ι) := by
  haveI : SecondCountableTopology (ι → Axis) := inferInstance
  haveI : SecondCountableTopology (ι → ℝ) := inferInstance
  unfold Data
  infer_instance

def pol (x : Data ι) (i : ι) := (x.1 i).val
def direction (x : Data ι) (i : ι) := (x.2.1 i).val
def lengthAt (x : Data ι) (i : ι) := x.2.2 i
def transfers (x : Data ι) (i : ι) := lengthAt x i • direction x i
def dressed (x : Data ι) (t : ℝ) (i : ι) := Real.sqrt t • transfers x i

def chargeRow (S : Finset ι) (x : Data ι) (t : ℝ) (k : Momentum) :=
  rowValue .closed (pol x) (dressed x t) S k

omit [Fintype ι] [DecidableEq ι] in
theorem transfer_length (x : Data ι) (i : ι) : ‖transfers x i‖=|lengthAt x i| := by
  rw [transfers,norm_smul,direction,(x.2.1 i).property,mul_one,Real.norm_eq_abs]

theorem closed_rows (S : Finset ι) :
    ∃ A : Data ι × ℝ → ℝ × Momentum → Spin, Uniform circulation A ∧ ∀ x t,
      Integrable (chargeRow S x t) ∧
      (∫ k,chargeRow S x t k)=
        ((Real.sqrt t)^S.card * ∏ i∈S,lengthAt x i) • (∫ p,A (x,t) p ∂circulation) := by
  have h := rooted_packet (X:=Data ι × ℝ) S (u:=fun p => pol p.1)
    (v:=fun p => direction p.1) (r:=fun p i => Real.sqrt p.2 * lengthAt p.1 i)
    (fun i => by unfold pol;fun_prop) (fun x i => (x.1.1 i).property.le)
    (fun i => by unfold lengthAt;fun_prop) (fun i => by unfold direction;fun_prop)
    (fun x i => (x.1.2.1 i).property.le)
  obtain ⟨A,hA,eA⟩ := h
  refine ⟨A,hA,fun x t => ?_⟩
  have he : dressed x t=fun i => (Real.sqrt t*lengthAt x i) • direction x i := by
    funext i;rw [dressed,transfers,smul_smul]
  unfold chargeRow
  rw [he]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const] using eA (x,t)

abbrev closedMeasure := dt.prod circulation

def physicalCost (d : ℕ) (L m t : ℝ) (N : ℕ) :=
  W d L t/(2*t) * Real.exp (-(m^2)*t) * (Real.sqrt t)^N/t^2

theorem cost_eq (d : ℕ) (L m : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) :
    physicalCost d L m t N*(Real.sqrt t)^N=cost d N L m t := by
  have he : (Real.sqrt t)^N*(Real.sqrt t)^N=t^N := by
    rw [←mul_pow,Real.mul_self_sqrt ht.le]
  rw [physicalCost,cost,div_mul_eq_mul_div,mul_assoc _ ((Real.sqrt t)^N),he]
  ring

end UV.PairPlane.Diagonal

end

/-! Complete scalar-time weight including the four-dimensional
Jacobian. The full absolute density is integrated jointly. The
unrooted density occurs only under the charged integral at fixed t. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L m : ℝ}

def paid (d N : ℕ) (L m t : ℝ) : ℂ := cost d N L m t

theorem paid_int (d : ℕ) {N : ℕ} (hN : 2≤N) (hL : 0<L) (hm : 0<m) :
    Integrable (paid d N L m) dt := (cost_int d hN hL hm).ofReal

theorem paid_meas (d N : ℕ) (L m : ℝ) : Measurable (paid d N L m) := by
  have hw := W_measurable d L
  unfold paid cost
  fun_prop

def charged (d : ℕ) (L m : ℝ) (S : Finset ι) (x : Data ι) (t : ℝ) :=
  physicalCost d L m t S.card • (∫ k,chargeRow S x t k)

def realized (d : ℕ) (L m : ℝ) (S : Finset ι)
    (A : Data ι → ℝ × ℝ × Momentum → Spin) :=
  Uniform closedMeasure A ∧ ∀ x,
    Integrable (charged d L m S x) dt ∧
    (∫ t,charged d L m S x t ∂dt) =
      (∏ i∈S,lengthAt x i) • (∫ p,A x p ∂closedMeasure)

theorem closed_vertex (d : ℕ) (hL : 0<L) (hm : 0<m) (S : Finset ι) (hS : 2≤S.card) :
    ∃ A,realized d L m S A := by
  obtain ⟨B,hB,eB⟩ := closed_rows S
  let A := layer (paid d S.card L m) B
  have h : Uniform closedMeasure A :=
    layer_uniform hB (paid_meas _ _ _ _) (paid_int d hS hL hm)
  refine ⟨A,h,fun x => ?_⟩
  let r := ∏ i∈S,lengthAt x i
  have ha : Integrable (A x) (dt.prod circulation) := fiber_int h x
  have e : (fun t => r • (∫ p,A x (t,p) ∂circulation)) =ᵐ[dt] charged d L m S x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [A,layer,integral_smul,paid,real_spin,charged,(eB x t).2,r,smul_smul]
    rw [mul_comm (∏ i∈S,lengthAt x i),←mul_assoc (physicalCost _ _ _ _ _),
      cost_eq d L m ht]
  refine ⟨(ha.integral_prod_left.smul r).congr e,?_⟩
  rw [← integral_congr_ae e,integral_smul,←integral_prod _ ha]

theorem closed_density (d : ℕ) (hL : 0<L) (hm : 0<m) (S : Finset ι) (hS : 2≤S.card) :
    ∃ A,realized d L m S A ∧ ∃ C : ℝ,0≤C ∧ ∀ x : Data ι,
      (∫ p,‖(∏ i∈S,lengthAt x i) • A x p‖ ∂closedMeasure) ≤
        C*(∏ i∈S,‖transfers x i‖) := by
  obtain ⟨A,hA⟩ := closed_vertex d hL hm S hS
  obtain ⟨C,hc,ha⟩ := hA.1.2.1
  refine ⟨A,hA,C,hc,fun x => ?_⟩
  simp only [norm_smul,integral_const_mul,norm_prod,transfer_length,Real.norm_eq_abs]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (ha x).2 (Finset.prod_nonneg fun i _ => abs_nonneg _)

end UV.PairPlane.Diagonal

end

/-! Any fixed spin contraction is allowed, in particular the
closed trace or a selected open matrix element. Separate charged
variables are retained in the finite product. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X Ω : Type} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} {F : X → Ω → Spin}

def Bound (ν : Measure Ω) (H : X → Ω → ℂ) :=
  Measurable (Function.uncurry H) ∧
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (H x) ν ∧ (∫ y,‖H x y‖ ∂ν)≤C

def Limit (ν : Measure Ω) (H : X → Ω → ℂ) :=
  Continuous (fun x => ∫ y,H x y ∂ν)

def trace : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.trace
    map_add' := fun A B => Matrix.trace_add A B
    map_smul' := fun a A => Matrix.trace_smul a A }

def entry (i j : Fin 4) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

omit [TopologicalSpace X] in
theorem element_cost (P : Spin →L[ℂ] ℂ) (hm : Measurable (Function.uncurry F))
    (hb : ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (F x) ν ∧ (∫ y,‖F x y‖ ∂ν)≤C) :
    Bound ν (fun x y => P (F x y)) := by
  obtain ⟨C,hc,ha⟩ := hb
  refine ⟨P.continuous.measurable.comp hm,‖P‖*C,by positivity,fun x => ?_⟩
  have hi := P.integrable_comp (ha x).1
  refine ⟨hi,?_⟩
  exact (integral_mono hi.norm ((ha x).1.norm.const_mul ‖P‖)
    (fun y => P.le_opNorm (F x y))).trans ((integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (ha x).2 P.opNorm_nonneg))

theorem element_uniform (P : Spin →L[ℂ] ℂ) (h : Uniform ν F) :
    Bound ν (fun x y => P (F x y)) ∧ Limit ν (fun x y => P (F x y)) := by
  refine ⟨element_cost P h.1 h.2.1,?_⟩
  unfold Limit
  simp_rw [P.integral_comp_comm (fiber_int h _)]
  exact P.continuous.comp h.2.2

omit [TopologicalSpace X] in
theorem bound_pull {T : Type} [MeasurableSpace T] {H : X → Ω → ℂ}
    (h : Bound ν H) {g : T → X} (hg : Measurable g) : Bound ν (fun x => H (g x)) := by
  obtain ⟨hm,C,hc,ha⟩ := h
  exact ⟨hm.comp ((hg.comp measurable_fst).prodMk measurable_snd),
    C,hc,fun x => ha (g x)⟩

end UV.PairPlane.Diagonal

end

/-! Joint integration over a finite family of vertices. The
integration spaces may differ, so charged open and closed sources
can participate in the same graph. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X V : Type} [Fintype V] {Y : V → Type} [∀ i,MeasurableSpace (Y i)]
    {μ : ∀ i,Measure (Y i)} [∀ i,SigmaFinite (μ i)]
    {H : ∀ i,X → Y i → ℂ}

def assemble (H : ∀ i,X → Y i → ℂ) (x : X) (y : ∀ i,Y i) := ∏ i,H i x (y i)

theorem vertex_bound [MeasurableSpace X] (h : ∀ i,Bound (μ i) (H i)) :
    Bound (Measure.pi μ) (assemble H) := by
  choose C hc hb using (fun i => (h i).2)
  refine ⟨?_,∏ i,C i,Finset.prod_nonneg fun i _ => hc i,fun x => ?_⟩
  · unfold Function.uncurry assemble
    exact Finset.measurable_prod _ fun i _ =>
      (h i).1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · refine ⟨Integrable.fintype_prod_dep (fun i => (hb i x).1),?_⟩
    simp only [assemble,norm_prod]
    rw [integral_fintype_prod_eq_prod (fun i y => ‖H i x y‖)]
    exact Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i _ => (hb i x).2)

theorem vertex_limit [TopologicalSpace X] (h : ∀ i,Limit (μ i) (H i)) :
    Limit (Measure.pi μ) (assemble H) := by
  unfold Limit assemble
  have he (x : X) := integral_fintype_prod_eq_prod (μ:=μ) (fun i y => H i x y)
  simp_rw [he]
  exact continuous_finset_prod _ fun i _ => h i

end UV.PairPlane.Diagonal

end

/-! Sew the independent charged variables to a photon integral
before taking absolute values. Continuity of the integrated
coefficient only needs almost-everywhere continuity of the routed
data at the parameter of interest. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X Ω Q : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Q]
    {ν : Measure Ω} [SFinite ν] {μ : Measure Q} [SFinite μ]
    {F : X → Ω → ℂ}

def sew (F : X → Ω → ℂ) (g : Q → X) (P : Q → ℂ) (z : Q × Ω) :=
  P z.1*F (g z.1) z.2

omit [SFinite μ] in
theorem sew_int (h : Bound ν F) {g : Q → X} (hg : Measurable g)
    {P : Q → ℂ} (hp : Measurable P) (hi : Integrable P μ) :
    Integrable (sew F g P) (μ.prod ν) := by
  obtain ⟨hf,A,_,ha⟩ := h
  have hm : AEStronglyMeasurable (sew F g P) (μ.prod ν) :=
    ((hp.comp measurable_fst).mul
      (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun q => (ha (g q)).1.const_mul (P q),?_⟩
  refine (hi.norm.mul_const A).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with q
  simp only [sew,norm_mul,integral_const_mul]
  rw [norm_norm,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ha _).2 (norm_nonneg _)

theorem sew_value (h : Bound ν F) {g : Q → X} (hg : Measurable g)
    {P : Q → ℂ} (hp : Measurable P) (hi : Integrable P μ) :
    (∫ z,sew F g P z ∂μ.prod ν)=(∫ q,P q * (∫ y,F (g q) y ∂ν) ∂μ) := by
  rw [integral_prod _ (sew_int h hg hp hi)]
  simp only [sew,integral_const_mul]

theorem sew_soft [TopologicalSpace X] (h : Bound ν F) (hc : Limit ν F)
    {g : ℝ → Q → X} (hg : ∀ r,Measurable (g r))
    {P : ℝ → Q → ℂ} (hp : ∀ r,Measurable (P r))
    {B : Q → ℝ} (hb : Integrable B μ) (hd : ∀ r q,‖P r q‖≤B q)
    (hg' : ∀ᵐ q ∂μ,ContinuousAt (fun r => g r q) 0)
    (hp' : ∀ᵐ q ∂μ,ContinuousAt (fun r => P r q) 0) :
    ContinuousAt (fun r => ∫ z,sew F (g r) (P r) z ∂μ.prod ν) 0 := by
  have hi (r) : Integrable (P r) μ :=
    hb.mono' (hp r).aestronglyMeasurable (ae_of_all _ (hd r))
  have he (r) := sew_value h (hg r) (hp r) (hi r)
  simp_rw [he]
  obtain ⟨hf,A,ha,H⟩ := h
  refine continuousAt_of_dominated (bound:=fun q => B q*A) (.of_forall fun r => ?_)
    (.of_forall fun r => ae_of_all _ fun q => ?_) (hb.mul_const A) ?_
  · exact ((hp r).mul (hf.stronglyMeasurable.integral_prod_right'.measurable.comp
      (hg r))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hd r q) ((norm_integral_le_integral_norm _).trans (H _).2)
      (norm_nonneg _) ((norm_nonneg _).trans (hd r q))
  filter_upwards [hg',hp'] with q hq hq'
  exact hq'.mul ((show Continuous (fun x => ∫ y,F x y ∂ν) from hc).continuousAt.comp
    (f:=fun r => g r q) hq)

end UV.PairPlane.Diagonal

end

/-! The transverse propagator in a four-dimensional Euclidean
sector chart. Its direction is unit, including in data stored at
exceptional transfers. The projector is set to zero on the omitted
zero mode. Physical pole prescriptions are unchanged. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
abbrev Direction := SectorPlane.UnitVector OSFourSpace
def normal (k : OSFourSpace) : Direction :=
  ⟨if k=0 then (osAxis 0).val else ‖k‖⁻¹ • k,by
    by_cases h : k=0
    · rw [if_pos h];exact (osAxis 0).property
    rw [if_neg h,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]⟩

theorem restore (k : OSFourSpace) : ‖k‖ • (normal k).val=k := by
  by_cases h : k=0
  · simp [h]
  simp only [normal,if_neg h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem normal_meas : Measurable normal := by
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_singleton 0)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

theorem normal_cont {k : OSFourSpace} (hk : k≠0) : ContinuousAt normal k := by
  change Tendsto normal (𝓝 k) (𝓝 (normal k))
  rw [tendsto_subtype_rng]
  have e : (fun p : OSFourSpace => if p=0 then (osAxis 0).val else ‖p‖⁻¹ • p)
      =ᶠ[𝓝 k] (fun p => ‖p‖⁻¹ • p) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hk)).smul continuousAt_id).congr e.symm

def projectionT (a b : Direction) (k : OSFourSpace) : ℝ :=
  if k=0 then 0 else ⟪a.val,b.val⟫-⟪a.val,(normal k).val⟫*⟪b.val,(normal k).val⟫

theorem unit_pair (a b : Direction) : |⟪a.val,b.val⟫|≤1 := by
  simpa only [a.property,b.property,one_mul] using abs_real_inner_le_norm a.val b.val

theorem projection_bound (a b : Direction) (k : OSFourSpace) :
    |projectionT a b k|≤2 := by
  unfold projectionT
  split
  · norm_num
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [unit_pair a b,mul_le_mul (unit_pair a (normal k))
    (unit_pair b (normal k)) (abs_nonneg _) zero_le_one]

theorem projection_meas (a b : Direction) : Measurable (projectionT a b) := by
  have h := normal_meas.subtype_val
  unfold projectionT
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

theorem projection_cont (a b : Direction) {k : OSFourSpace} (hk : k≠0) :
    ContinuousAt (projectionT a b) k := by
  have h : ContinuousAt (fun p => (normal p).val) k :=
    continuousAt_subtype_val.comp (f:=normal) (normal_cont hk)
  have e : projectionT a b =ᶠ[𝓝 k] (fun p =>
      ⟪a.val,b.val⟫-⟪a.val,(normal p).val⟫*⟪b.val,(normal p).val⟫) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  apply ContinuousAt.congr _ e.symm
  fun_prop

end UV.PairPlane.Diagonal

end

/-! The two end readouts multiply to the physical shell square.
For closed legs the radial gains cancel the full Maxwell
denominator. Open graphs also admit the prescribed bounded
infrared replacement without changing any hard momentum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {δ : Type} [Fintype δ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (L : ℝ)
def shell (q : OSFourSpace) := normalShellCharacteristic (L • T q)

theorem shell_cont : Continuous (shell T L) :=
  normal_shell_characteristic_continuous.comp (continuous_const.smul T.continuous)

theorem shell_bound (q : OSFourSpace) : ‖shell T L q‖≤1 := normal_shell_characteristic_le_one _

theorem shell_even (q : OSFourSpace) : shell T L (-q)=shell T L q := by
  rw [shell,map_neg,smul_neg,normal_shell_characteristic_radial (norm_neg _)]
  rfl

theorem shell_pair (q : OSFourSpace) : shell T L q*shell T L (-q)=edge T L q := by
  rw [shell_even]
  change shell T L q*shell T L q=↑(‖shell T L q‖^2)
  have h : ((shell T L q).re:ℂ)=shell T L q := normal_shell_characteristic_real _
  rw [←h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq]

def link (a b : Direction) (q : OSFourSpace) := shell T L q*shell T L (-q)*projectionT a b q

theorem link_bound (a b : Direction) (q : OSFourSpace) :
    ‖link T L a b q‖≤2*edge T L q := by
  rw [link,shell_pair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (edge_bound _ _ _).1,
    Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (projection_bound a b q) (edge_bound _ _ _).1

theorem link_meas (a b : Direction) : Measurable (link T L a b) :=
  ((shell_cont T L).measurable.mul ((shell_cont T L).measurable.comp measurable_neg)).mul
    (Complex.measurable_ofReal.comp (projection_meas a b))

theorem link_cont (a b : Direction) {q : OSFourSpace} (hq : q≠0) :
    ContinuousAt (link T L a b) q :=
  ((shell_cont T L).continuousAt.mul ((shell_cont T L).comp continuous_neg).continuousAt).mul
    (Complex.continuous_ofReal.continuousAt.comp (projection_cont a b hq))

theorem closed_link (a b : Direction) (q : OSFourSpace) :
    (‖q‖:ℂ)*↑‖-q‖*(link T L a b q/↑(‖q‖^2:ℝ))=link T L a b q := by
  by_cases h : q=0
  · simp [h,link,projectionT]
  rw [norm_neg,Complex.ofReal_pow,←sq,mul_div_cancel₀ _ (pow_ne_zero _ (by
    exact_mod_cast (norm_ne_zero_iff.mpr h)))]

def IRBound (P : OSFourSpace → ℝ) (C : ℝ) :=
  Measurable P ∧ 0≤C ∧ ∀ q,|P q| *(1+‖q‖)^2≤C

def cap (r : ℝ) (q : OSFourSpace) := (max r ‖q‖ ^2)⁻¹

theorem cap_bound {r : ℝ} (hr : 0<r) : IRBound (cap r) ((r⁻¹+1)^2) := by
  refine ⟨by unfold cap;fun_prop,sq_nonneg _,fun q => ?_⟩
  have hh := hr.trans_le (le_max_left r ‖q‖)
  rw [cap,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add ((le_mul_inv_iff₀ hr).mpr (by rw [one_mul];exact le_max_left _ _))
    (le_max_right _ _)

end UV.PairPlane.Diagonal

end

/-! Use the grounded incidence basis of the contracted photon
multigraph. Chords include self-loops. Properness is checked by
the incidence deletion test, independently of external momenta. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    (R : WilsonIncidenceBasis A)

abbrev Chords (R : WilsonIncidenceBasis A) := R.Chord → OSFourSpace
abbrev freeMeasure := Measure.pi (fun _ : R.Chord => (volume : Measure OSFourSpace))

def ProperGraph (A : E → Fin n → ℝ) :=
  ∀ e,A e ∈ Submodule.span ℝ (A '' {j | j≠e})

theorem routes_meas (b : Fin n → OSFourSpace) :
    Measurable (R.flow b) := by
  apply measurable_pi_lambda
  intro e
  by_cases h : e∈R.tree
  · simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree]
    exact (wilson_affine_transfer_continuous _ _).measurable
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact measurable_pi_apply _

theorem routes_cont {b : ℝ → Fin n → OSFourSpace} (hb : Continuous b) (z : Chords R) :
    Continuous (fun r => R.flow (b r) z) := by
  apply continuous_pi
  intro e
  by_cases h : e∈R.tree
  · let j : R.tree := ⟨e,h⟩
    have hc : Continuous (fun r => R.offset (b r) j) := by
      have ht : Continuous (fun r (k : Fin 4) => R.basis.coord j (fun v => b r v k)) := by
        apply continuous_pi
        intro k
        exact (R.basis.coord j).continuous_of_finiteDimensional.comp
          (show Continuous (fun r i => b r i k) by fun_prop)
      exact (PiLp.continuous_toLp 2 _).comp ht
    simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree,
      wilsonAffineTransfer]
    exact hc.add continuous_const
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact continuous_const

theorem nonzero_route (h : ProperGraph A) (b : Fin n → OSFourSpace) :
    ∀ᵐ z ∂freeMeasure R,∀ e,R.flow b z e≠0 := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : e∈R.tree
  · let j : R.tree := ⟨e,he⟩
    simp only [WilsonIncidenceBasis.flow,dif_pos he,WilsonIncidenceBasis.onTree]
    exact wilson_affine_transfer_null _ (R.active_of_deletion j (h e))
  · simp only [WilsonIncidenceBasis.flow,dif_neg he]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : R.Chord =>
      (volume : Measure OSFourSpace)) (⟨e,he⟩ : R.Chord)).ae
      (show ∀ᵐ x : OSFourSpace,x≠0 from ae_iff.mpr (by simp))

variable {δ : Type} [Fintype δ] (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)

theorem chord_int {L : ℝ} (hL : 0<L) :
    Integrable (fun z : Chords R => ∏ c,edge T L (z c)) (freeMeasure R) :=
  Integrable.fintype_prod fun _ => edge_int T hL

end UV.PairPlane.Diagonal

end

/-! A single photon majorant for all external transfers. Tree
factors use their uniform bound, while every free chord retains
the full rank-four shell square. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    {δ : Type} [Fintype δ] (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) {L : ℝ}
    (R : WilsonIncidenceBasis A)

def chordMajorant (L C : ℝ) (z : Chords R) :=
  (2*C)^Fintype.card E * ∏ c,edge T L (z c)

def lines (L : ℝ) (a b : E → Direction) (W : E → OSFourSpace → ℂ)
    (q : E → OSFourSpace) := ∏ e,W e (q e)*link T L (a e) (b e) (q e)

theorem all_edges (L : ℝ) (b : Fin n → OSFourSpace) (z : Chords R) :
    (∏ e,edge T L (R.flow b z e))≤∏ c,edge T L (z c) := by
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun e => e∈R.tree)]
  have he (c : R.Chord) : edge T L (R.flow b z c)=edge T L (z c) := by rw [R.chord_flow]
  have hc : (∏ c : R.Chord,edge T L (R.flow b z c))=∏ c,edge T L (z c) :=
    Finset.prod_congr rfl fun c _ => he c
  rw [hc]
  apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (edge_bound _ _ _).1)
  exact Finset.prod_le_one (fun _ _ => (edge_bound _ _ _).1) (fun _ _ => (edge_bound _ _ _).2)

theorem route_bound (a b : E → Direction) {W : E → OSFourSpace → ℂ}
    {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C) (L : ℝ)
    (d : Fin n → OSFourSpace) (z : Chords R) :
    ‖lines T L a b W (R.flow d z)‖≤chordMajorant T R L C z := by
  rw [lines,norm_prod]
  apply le_trans (b:=∏ e,2*C*edge T L (R.flow d z e))
  · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro e _
    rw [norm_mul,mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul (hw _ _) (link_bound _ _ _ _ _) (norm_nonneg _) hC
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,chordMajorant]
  exact mul_le_mul_of_nonneg_left (all_edges T R L d z) (by positivity)

theorem chord_majorant_int (hL : 0<L) (C : ℝ) :
    Integrable (chordMajorant T R L C) (freeMeasure R) :=
  (chord_int R T hL).const_mul _

omit [DecidableEq E] in
theorem lines_meas (a b : E → Direction) {W : E → OSFourSpace → ℂ}
    (hw : ∀ e,Measurable (W e)) (L : ℝ) : Measurable (lines T L a b W) :=
  Finset.measurable_prod _ fun e _ => ((hw e).comp (measurable_pi_apply e)).mul
    ((link_meas _ _ _ _).comp (measurable_pi_apply e))

theorem lines_int (a b : E → Direction) {W : E → OSFourSpace → ℂ} (hL : 0<L)
    {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C) (hm : ∀ e,Measurable (W e))
    (d : Fin n → OSFourSpace) :
    Integrable (fun z => lines T L a b W (R.flow d z)) (freeMeasure R) :=
  (chord_majorant_int T R hL C).mono'
    ((lines_meas T a b hm L).comp (routes_meas R d)).aestronglyMeasurable
    (ae_of_all _ (route_bound T R a b hC hw L d))

end UV.PairPlane.Diagonal

end

/-! One label per incidence, including two different labels on a
self-loop. An internal line supplies opposite transfers with
unit directions. At an external soft limit the direction is
held fixed and the length alone tends to zero. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X : Type}
abbrev Leg (E X : Type) := X ⊕ E × Bool

def orient (k : OSFourSpace) (s : Bool) := if s then -k else k

theorem orient_norm (k : OSFourSpace) (s : Bool) : ‖orient k s‖=‖k‖ := by
  cases s <;> simp [orient]

theorem orient_cont (s : Bool) : Continuous (fun k => orient k s) := by
  cases s <;> simp [orient] <;> fun_prop

def sockets (a b : E → Direction) (x : Data X) (q : E → OSFourSpace) : Data (Leg E X) :=
  (Sum.elim x.1 (fun e => if e.2 then b e.1 else a e.1),
    Sum.elim x.2.1 (fun e => normal (orient (q e.1) e.2)),
    Sum.elim x.2.2 (fun e => ‖q e.1‖))

theorem socket_external (a b : E → Direction) (x : Data X) (q : E → OSFourSpace)
    (l : X) : transfers (sockets a b x q) (.inl l)=transfers x l := rfl

theorem socket_internal (a b : E → Direction) (x : Data X) (q : E → OSFourSpace)
    (e : E) (s : Bool) :
    transfers (sockets a b x q) (.inr (e,s))=orient (q e) s := by
  change ‖q e‖ • (normal (orient (q e) s)).val=_
  simpa only [orient_norm] using restore (orient (q e) s)

theorem sockets_meas (a b : E → Direction) (x : Data X) :
    Measurable (sockets a b x) := by
  refine measurable_const.prodMk (Measurable.prodMk ?_ ?_)
  · apply measurable_pi_lambda
    rintro (l|⟨e,s⟩)
    · exact measurable_const
    · exact normal_meas.comp ((orient_cont s).measurable.comp (measurable_pi_apply e))
  · apply measurable_pi_lambda
    rintro (l|⟨e,s⟩)
    · exact measurable_const
    · exact (measurable_pi_apply e).norm

theorem sockets_soft (a b : E → Direction) {x : ℝ → Data X} (hx : ContinuousAt x 0)
    {q : ℝ → E → OSFourSpace} (hq : ContinuousAt q 0) (hn : ∀ e,q 0 e ≠0) :
    ContinuousAt (fun r => sockets a b (x r) (q r)) 0 := by
  refine ContinuousAt.prodMk (continuousAt_pi.mpr ?_)
    ((continuousAt_pi.mpr ?_).prodMk (continuousAt_pi.mpr ?_))
  · rintro (l|⟨e,s⟩)
    · exact (continuousAt_pi.mp hx.fst l)
    · exact continuousAt_const
  · rintro (l|⟨e,s⟩)
    · exact continuousAt_pi.mp hx.snd.fst l
    · have h : orient (q 0 e) s ≠ 0 := by
        cases s <;> simp [orient,hn e]
      exact (normal_cont h).comp (f:=fun r => orient (q r e) s)
        ((orient_cont s).continuousAt.comp (f:=fun r => q r e) (continuousAt_pi.mp hq e))
  rintro (l|⟨e,s⟩)
  · exact continuousAt_pi.mp hx.snd.snd l
  · exact (continuousAt_pi.mp hq e).norm

end UV.PairPlane.Diagonal

end

/-! The complete charged densities are integrated jointly with
all independent photons. A proper graph has an almost-everywhere
regular limit of its internal directions, even at exceptional
external data. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem local_product {E : Type} (U : Finset E) {f : E → ℝ → ℂ}
    (h : ∀ e∈U,ContinuousAt (f e) 0) : ContinuousAt (fun r => ∏ e∈U,f e r) 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact continuousAt_const
  | @insert e S he ih =>
    simp only [Finset.prod_insert he]
    exact (h e (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {E X Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E X) → Ω → ℂ} {L : ℝ}

def graph (L : ℝ) (F : Data (Leg E X) → Ω → ℂ) (W : E → OSFourSpace → ℂ)
    (x : Data X) (d : Fin n → OSFourSpace) :=
  sew F (fun z => sockets a b x (R.flow d z)) (fun z => lines T L a b W (R.flow d z))

theorem graph_bound (hL : 0<L) (h : Bound ν F)
    {W : E → OSFourSpace → ℂ} {C : ℝ} (hC : 0≤C) (hw : ∀ e q,‖W e q‖≤C)
    (hm : ∀ e,Measurable (W e)) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (graph T R a b L F W x d) ((freeMeasure R).prod ν) :=
  sew_int h ((sockets_meas a b x).comp (routes_meas R d))
    ((lines_meas T a b hm L).comp (routes_meas R d))
    (lines_int T R a b hL hC hw hm d)

theorem graph_limit (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {x : ℝ → Data X} (hx : ContinuousAt x 0)
    {d : ℝ → Fin n → OSFourSpace} (hd : Continuous d) :
    ContinuousAt (fun r => ∫ p,graph T R a b L F (fun _ _ => 1) (x r) (d r) p
      ∂(freeMeasure R).prod ν) 0 := by
  let W := fun (_ : E) (_ : OSFourSpace) => (1:ℂ)
  have hm (e) : Measurable (W e) := measurable_const
  have hw (e q) : ‖W e q‖≤1 := le_of_eq norm_one
  refine sew_soft h hc
    (g:=fun r z => sockets a b (x r) (R.flow (d r) z))
    (P:=fun r z => lines T L a b W (R.flow (d r) z))
    (fun r => (sockets_meas a b _).comp (routes_meas R _))
    (fun r => (lines_meas T a b hm L).comp (routes_meas R _))
    (chord_majorant_int T R hL 1)
    (fun r => route_bound T R a b zero_le_one hw L (d r)) ?_ ?_
  · filter_upwards [nonzero_route R hg (d 0)] with z hz
    exact sockets_soft a b hx (routes_cont R hd z).continuousAt hz
  filter_upwards [nonzero_route R hg (d 0)] with z hz
  unfold lines
  refine local_product Finset.univ
    (f:=fun e r => W e (R.flow (d r) z e)*link T L (a e) (b e) (R.flow (d r) z e))
    (fun e _ => continuousAt_const.mul ?_)
  exact (link_cont T L (a e) (b e) (hz e)).comp
    (f:=fun r => R.flow (d r) z e) (continuousAt_pi.mp (routes_cont R hd z).continuousAt e)

end UV.PairPlane.Diagonal

end

/-! At each incidence a closed vertex supplies its signed length
while an open vertex has no such factor. This identity is taken
on the complete density before applying the estimates. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X δ : Type} [Fintype E] [Fintype X] [Fintype δ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (L : ℝ) (a b : E → Direction)

def gain (c : Bool) (r : ℝ) : ℝ := if c then r else 1
def ends (c : Leg E X → Bool) (e : E) (q : OSFourSpace) :=
  gain (c (.inr (e,false))) ‖q‖ * gain (c (.inr (e,true))) ‖q‖
def residual (c : Leg E X → Bool) (P : OSFourSpace → ℝ) (e : E) (q : OSFourSpace) : ℂ :=
  ↑(ends c e q)*↑(P q)
def outside (c : Leg E X → Bool) (x : Data X) :=
  ∏ i,gain (c (.inl i)) (lengthAt x i)

theorem collect_gains (c : Leg E X → Bool) (x : Data X) (q : E → OSFourSpace) :
    (∏ l,gain (c l) (lengthAt (sockets a b x q) l)) =
      outside c x * ∏ e,ends c e (q e) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  simp only [outside,ends,sockets,lengthAt,Sum.elim_inl,Sum.elim_inr,mul_comm]

omit [Fintype E] [Fintype X] in
theorem residual_bound (c : Leg E X → Bool) {P : OSFourSpace → ℝ} {C : ℝ}
    (h : IRBound P C) (e : E) (q : OSFourSpace) : ‖residual c P e q‖≤C := by
  have h₁ (d : Bool) : |gain d ‖q‖| ≤ 1+‖q‖ := by
    cases d <;> simp [gain]
  rw [residual,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,ends,abs_mul,mul_comm _ |P q|]
  apply le_trans _ (h.2.2 q)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (abs_nonneg _) (by positivity))
    (abs_nonneg _)

omit [Fintype E] [Fintype X] in
theorem residual_meas (c : Leg E X → Bool) {P : OSFourSpace → ℝ} {C : ℝ}
    (h : IRBound P C) (e : E) : Measurable (residual c P e) := by
  have hg (s : Bool) : Measurable (fun q : OSFourSpace => gain s ‖q‖) := by
    cases s
    · exact measurable_const
    · exact measurable_id.norm
  exact (Complex.continuous_ofReal.measurable.comp ((hg _).mul (hg _))).mul
    (Complex.continuous_ofReal.measurable.comp h.1)

def maxwell (q : OSFourSpace) := (‖q‖^2)⁻¹

omit [Fintype X] in
theorem cancel_all (q : E → OSFourSpace) :
    lines T L a b (residual (X:=X) (fun _ => true) maxwell) q =
      lines T L a b (fun _ _ => 1) q := by
  apply Finset.prod_congr rfl
  intro e _
  simp only [residual,ends,gain,if_true,maxwell,Complex.ofReal_mul,one_mul]
  rw [Complex.ofReal_inv,mul_assoc,←div_eq_inv_mul]
  simpa only [norm_neg] using closed_link T L (a e) (b e) (q e)

end UV.PairPlane.Diagonal

end

/-! The exact product of the Maxwell lines and gains from each
charged vertex. The amplitudes here omit only fixed scalar coupling
constants. Each source test carries the same rank-four shell factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E X) → Ω → ℂ} {L : ℝ}

def probes (L : ℝ) (x : Data X) := ∏ i,shell T L (transfers x i)
def density (L : ℝ) (F : Data (Leg E X) → Ω → ℂ) (c : Leg E X → Bool)
    (P : OSFourSpace → ℝ) (x : Data X) (d : Fin n → OSFourSpace) (z : Chords R × Ω) :=
  let q := R.flow d z.1
  let y := sockets a b x q
  probes T L x * ((∏ l,((gain (c l) (lengthAt y l)):ℂ)) *
    ((∏ e,(P (q e):ℂ)*link T L (a e) (b e) (q e))*F y z.2))

omit [MeasurableSpace Ω] in
theorem collect_lines (x : Data X) (c : Leg E X → Bool) (P : OSFourSpace → ℝ)
    (d : Fin n → OSFourSpace) :
    density T R a b L F c P x d =
      fun z => (probes T L x*outside c x)*graph T R a b L F (residual c P) x d z := by
  funext z
  simp only [density,←Complex.ofReal_prod,collect_gains,graph,sew,lines,residual]
  simp only [Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_mul_distrib]
  ring

theorem open_graph (hL : 0<L) (h : Bound ν F) (c : Leg E X → Bool)
    {P : OSFourSpace → ℝ} {C : ℝ} (hir : IRBound P C) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (density T R a b L F c P x d) ((freeMeasure R).prod ν) := by
  rw [collect_lines]
  exact (graph_bound T R a b hL h hir.2.1 (residual_bound c hir)
    (residual_meas c hir) x d).const_mul _

omit [MeasurableSpace Ω] in
theorem closed_formula (x : Data X) (d : Fin n → OSFourSpace) :
    density T R a b L F (fun _ => true) maxwell x d =
      fun z => (probes T L x * ↑(∏ i,lengthAt x i))*
        graph T R a b L F (fun _ _ => 1) x d z := by
  rw [collect_lines]
  simp only [graph,sew,cancel_all,outside,gain,if_true]

theorem closed_graph (hL : 0<L) (h : Bound ν F) (x : Data X) (d : Fin n → OSFourSpace) :
    Integrable (density T R a b L F (fun _ => true) maxwell x d) ((freeMeasure R).prod ν) := by
  rw [closed_formula]
  exact (graph_bound T R a b (W:=fun _ _ => 1) hL h zero_le_one
    (fun _ _ => le_of_eq norm_one) (fun _ => measurable_const) x d).const_mul _

end UV.PairPlane.Diagonal

end

/-! The formal photon inverse on the three transverse components.
No scalar reduction of a matrix response, no convergence of the
coupling series, and no choice of a direction at the origin enter
the argument. Each coefficient has a genuine limit along the chosen ray. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def regularRing : Subring (ℝ → ℂ) where
  carrier := {f | ContinuousAt f 0}
  add_mem' := fun hf hg => ContinuousAt.add hf hg
  mul_mem' := fun hf hg => ContinuousAt.mul hf hg
  zero_mem' := continuousAt_const
  one_mem' := continuousAt_const
  neg_mem' := fun hf => ContinuousAt.neg hf

abbrev RayValue := ↥regularRing
abbrev Transverse := Matrix (Fin 3) (Fin 3) RayValue
abbrev Formal := PowerSeries Transverse

def treeSeries (J : ℕ → Transverse) : Formal :=
  PowerSeries.mk fun n => if n=0 then 1 else J n

def inverseSeries (J : ℕ → Transverse) := PowerSeries.invOfUnit (treeSeries J) 1

theorem unit_tree (J : ℕ → Transverse) :
    PowerSeries.constantCoeff (treeSeries J)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,treeSeries,PowerSeries.coeff_mk,if_pos rfl]

theorem formal_inverse (J : ℕ → Transverse) :
    treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      PowerSeries.constantCoeff (inverseSeries J)=1 :=
  ⟨PowerSeries.mul_invOfUnit _ 1 (unit_tree J),PowerSeries.invOfUnit_mul _ 1 (unit_tree J),
    by simp [inverseSeries]⟩

def diagonalResidue (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) :=
  PowerSeries.coeff n (inverseSeries J) i j

def transversePole (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) (r : ℝ) :=
  (diagonalResidue J n i j).val r/((r:ℂ)^2)

theorem pole_limit (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) :
    Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r) (𝓝[>] 0)
      (𝓝 ((diagonalResidue J n i j).val 0)) := by
  have h : ContinuousAt (diagonalResidue J n i j).val 0 := (diagonalResidue J n i j).property
  apply (h.continuousWithinAt (s:=Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (mem_Ioi.mp hr))))).symm

theorem tree_residue (J : ℕ → Transverse) (i : Fin 3) :
    (diagonalResidue J 0 i i).val 0=1 := by
  rw [diagonalResidue,PowerSeries.coeff_zero_eq_constantCoeff_apply,(formal_inverse J).2.2,
    Matrix.one_apply_eq]
  rfl

end UV.PairPlane.Diagonal

end

/-! A marked open line has no charged loop momentum. Keep its two
spectral boundaries inside the joint integration and treat the
endpoint momentum as a free parameter. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {f : ℂ → ℂ} (hf : Frame f)
    (a : ℝ) {S : Finset ι}

def rescale (a : ℝ) (x : Data ι) (i : ι) := a⁻¹ • transfers x i
def endpoint (S : Finset ι) (s : Bool) (x : Data ι × Momentum) :=
  lineTerm (.charged f hf) (pol x.1) (rescale a x.1) S (a⁻¹ • x.2) s

theorem endpoint_cont (S : Finset ι) (s : Bool) :
    Continuous (Function.uncurry (endpoint hf a S s)) := by
  have h := jets_word (X:=(Data ι × Momentum) × ℝ)
    (u:=fun p => pol p.1.1) (q:=fun p => rescale a p.1.1)
    s continuous_snd (fun i => by unfold pol;fun_prop)
    (fun p i => (p.1.1.1 i).property.le)
    (fun i => by unfold rescale transfers lengthAt direction;fun_prop) ∅ [false] S
  have hc : Continuous (fun p : (Data ι × Momentum) × ℝ => (p,a⁻¹ • p.1.2)) := by fun_prop
  exact ((mult_cont (.charged f hf) s).comp continuous_snd).smul ((smooth h).comp hc)

def chainDensity (S : Finset ι) (x : Data ι × Momentum) (w : ℝ) :=
  ((a:ℂ)⁻¹^S.card*denomC⁻¹) • (endpoint hf a S false x w-endpoint hf a S true x w)

theorem endpoint_int (hS : S≠∅) (s) (x : Data ι × Momentum) :
    Integrable (endpoint hf a S s x) := term_int _ _ _ hS _ _

theorem chain_value (hS : S≠∅) (x : Data ι × Momentum) :
    (∫ w,chainDensity hf a S x w) =
      ((a:ℂ)⁻¹^S.card) • rowValue (.charged f hf) (pol x.1) (rescale a x.1) S
        (a⁻¹ • x.2) := by
  unfold chainDensity
  rw [integral_smul,integral_sub (endpoint_int hf a hS false x)
    (endpoint_int hf a hS true x),rowValue,smul_smul]
  rfl

theorem chain_cost (hS : S≠∅) :
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (chainDensity hf a S x) ∧
      (∫ w,‖chainDensity hf a S x w‖)≤C := by
  obtain ⟨C,hc,h⟩ := chain_uniform hf hS
  let c := (a:ℂ)⁻¹^S.card*denomC⁻¹
  refine ⟨‖c‖*(C+C),by positivity,fun x => ?_⟩
  have hi := endpoint_int hf a hS false x
  have hj := endpoint_int hf a hS true x
  refine ⟨(hi.sub hj).smul c,?_⟩
  simp only [chainDensity,norm_smul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  have hh (s) : (∫ w,‖endpoint hf a S s x w‖)≤C :=
    h (pol x.1) (fun i => (x.1.1 i).property.le) _ _ s
  apply (integral_mono (hi.sub hj).norm (hi.norm.add hj.norm)
    (fun w => norm_sub_le _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi.norm hj.norm]
  exact add_le_add (hh false) (hh true)

theorem open_element [Fintype ι] (hS : S≠∅) (P : Spin →L[ℂ] ℂ) :
    Bound volume (fun x w => P (chainDensity hf a S x w)) := by
  apply element_cost P _ (chain_cost hf a hS)
  have h := (endpoint_cont hf a S false).sub (endpoint_cont hf a S true)
  exact (continuous_const.smul h).measurable

end UV.PairPlane.Diagonal

end

/-! One label per source incidence. Open legs use the inverse of the
same kinetic operator. The closed coefficients carry one signed
length per incidence and use the proper-time measure. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
def sample : Bool → Type
  | true => ℝ × ℝ × Momentum
  | false => ℝ
instance sampleSpace : (b : Bool) → MeasurableSpace (sample b)
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ × Momentum))
  | false => inferInstanceAs (MeasurableSpace ℝ)

def measureAt : (b : Bool) → Measure (sample b)
  | true => closedMeasure
  | false => volume (α:=ℝ)

instance sampleSigma : (b : Bool) → SigmaFinite (measureAt b)
  | true => inferInstanceAs (SigmaFinite closedMeasure)
  | false => inferInstanceAs (SigmaFinite (volume (α:=ℝ)))

variable {ι : Type} [DecidableEq ι] {L a : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a)
    (P : Spin →L[ℂ] ℂ) (S : Finset ι)
abbrev EndpointData (ι : Type) := Data ι × Momentum

def radial (c : Bool) (x : Data ι) := ∏ i∈S,(gain c (lengthAt x i) : ℂ)

def complete (s : Bool) (x : EndpointData ι) :=
  if s then P (∫ t,charged d L (2*a) S x.1 t ∂dt)
  else P (((a:ℂ)⁻¹^S.card) • rowValue (.charged _ (open_frame d hL ha)) (pol x.1)
    (rescale a x.1) S (a⁻¹ • x.2))

def enough (s : Bool) (S : Finset ι) := if s then 2≤S.card else S≠∅

def models (s : Bool) (H : EndpointData ι → sample s → ℂ) :=
  Bound (measureAt s) H ∧ (s=true → Limit (measureAt s) H) ∧
  ∀ x,complete d hL ha P S s x = radial S s x.1 * (∫ w,H x w ∂measureAt s)

theorem open_model [Fintype ι] (hS : S≠∅) :
    ∃ H,models d hL ha P S false H := by
  let hf := open_frame d hL ha
  refine ⟨fun x w => P (chainDensity hf a S x w),open_element hf a hS P,
    fun h => Bool.noConfusion h,fun x => ?_⟩
  obtain ⟨_,_,hb⟩ := chain_cost hf a hS
  simp only [complete,Bool.false_eq_true,if_false,radial,gain,Complex.ofReal_one,
    Finset.prod_const_one,one_mul,measureAt]
  change _=∫ w : ℝ,P (chainDensity hf a S x w)
  rw [P.integral_comp_comm (hb x).1,chain_value _ _ hS]

theorem closed_model [Fintype ι] (hS : 2≤S.card) :
    ∃ H,models d hL ha P S true H := by
  obtain ⟨A,hA⟩ := closed_vertex d hL (show 0<2*a by positivity) S hS
  have h := element_uniform P (fiber_pull (T:=Prod.fst (β:=Momentum))
    hA.1 measurable_fst continuous_fst)
  refine ⟨fun x w => P (A x.1 w),h.1,fun _ => h.2,fun x => ?_⟩
  simp only [complete,if_true,radial,gain,←Complex.ofReal_prod,measureAt]
  change _= Complex.ofReal (∏ i∈S,lengthAt x.1 i)*(∫ w : ℝ × ℝ × Momentum,P (A x.1 w) ∂closedMeasure)
  rw [(hA.2 x.1).2,P.integral_comp_comm (fiber_int hA.1 _),
    ←real_spin,map_smul,smul_eq_mul]

theorem vertex_model [Fintype ι] (s : Bool) (hS : enough s S) :
    ∃ H,models d hL ha P S s H := by
  cases s
  · exact open_model d hL ha P S hS
  · exact closed_model d hL ha P S hS

end UV.PairPlane.Diagonal

end

/-! Assemble arbitrary complete vertices, before the photon
integration. Each incidence belongs to a unique vertex. The product
of signed lengths is taken over precisely the closed incidences. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {L a : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a) (P : V → Spin →L[ℂ] ℂ)
    (home : ι → V) (s : V → Bool)

def labels (v : V) := Finset.univ.filter (fun i => home i=v)
def factors (x : Data ι) := ∏ i,(gain (s (home i)) (lengthAt x i):ℂ)
def productValue (x : Data ι) (p : V → Momentum) :=
  ∏ v,complete d hL ha (P v) (labels home v) (s v) (x,p v)

omit [DecidableEq ι] in
theorem partition_legs (x : Data ι) :
    (∏ v,radial (labels home v) (s v) x)=factors home s x := by
  unfold factors
  rw [← Finset.prod_fiberwise Finset.univ home]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ h =>
    by rw [(Finset.mem_filter.mp h).2]

abbrev Charges (s : V → Bool) := ∀ v,sample (s v)
abbrev chargedMeasure := Measure.pi (fun v => measureAt (s v))

def realizesAll (F : Data ι × (V → Momentum) → Charges s → ℂ) :=
  Bound (chargedMeasure s) F ∧ ((∀ v,s v=true) → Limit (chargedMeasure s) F) ∧
    ∀ x p,productValue d hL ha P home s x p =
      factors home s x * (∫ y,F (x,p) y ∂chargedMeasure s)

theorem completion (hn : ∀ v,enough (s v) (labels home v)) :
    ∃ F,realizesAll d hL ha P home s F := by
  choose H hH using (fun v => vertex_model d hL ha (P v) (labels home v) (s v) (hn v))
  let g := fun v (z : Data ι × (V → Momentum)) => (z.1,z.2 v)
  let U := fun v (z : Data ι × (V → Momentum)) => H v (g v z)
  have hb (v) : Bound (measureAt (s v)) (U v) :=
    bound_pull (hH v).1 (g:=g v) (by unfold g;fun_prop)
  refine ⟨assemble U,vertex_bound hb,fun hc => vertex_limit (fun v => ?_),fun x p => ?_⟩
  · have ht := (hH v).2.1 (hc v)
    unfold Limit at ht
    exact ht.comp (show Continuous (g v) by unfold g;fun_prop)
  · have he (v) := (hH v).2.2 (x,p v)
    unfold productValue
    simp_rw [he]
    rw [Finset.prod_mul_distrib,partition_legs]
    unfold assemble chargedMeasure
    rw [integral_fintype_prod_eq_prod (fun v y => U v (x,p) y)]

end UV.PairPlane.Diagonal

end

/-! A one-incidence closed vertex is forced to have zero transfer.
Its complete integral is identically zero at every positive time,
so that omitting one-leg loops is exact. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem zero_mark (x : Data ι) (i : ι) (h : transfers x i=0) :
    lengthAt x i=0 := by
  have e := transfer_length x i
  rw [h,norm_zero] at e
  exact abs_eq_zero.mp e.symm

theorem one_point (d : ℕ) (L m t : ℝ) (x : Data ι) (i : ι)
    (h : (∑ j∈({i} : Finset ι),transfers x j)=0) :
    charged d L m {i} x t=0 := by
  rw [Finset.sum_singleton] at h
  obtain ⟨A,_,e⟩ := closed_rows ({i} : Finset ι)
  rw [charged,(e x t).2,Finset.prod_singleton,zero_mark x i h,mul_zero,zero_smul,smul_zero]

end UV.PairPlane.Diagonal

end

/-! Iterate genuine real derivatives on Hermitian sections and
complexify independently in each labelled direction. This fixes
the meaning of arbitrary plane-wave source variations. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    (D : Rule) (V : ι → Mat J)

def mixed (G : Mat J → Mat J) : List ι → Mat J → Mat J
  | [],B => G B
  | i::l,B =>
    deriv (fun r : ℝ => mixed G l (B+r • cosPart (V i))) 0+
      Complex.I • deriv (fun r : ℝ => mixed G l (B+r • sinPart (V i))) 0

theorem source_local {U : ι → Mat J} {S : Finset ι} (he : ∀ i∈S,V i=U i) :
    coefficient D B V S=coefficient D B U S := by
  unfold coefficient part
  simp_rw [response_local he]

variable [Nonempty J]

theorem single_label {S : Finset ι} {i : ι} (hi : i∉S) {A : Mat J}
    (h : IsHermitian B) (hA : IsHermitian A) :
    HasDerivAt (fun r : ℝ => coefficient D (B+r • A) V S)
      (coefficient D B (Function.update V i A) (insert i S)) 0 := by
  have e (j) (hj : j∈S) : Function.update V i A j=V j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  have hh := coefficient_step D h (Function.update V i A) S hi
    (by rw [Function.update_self];exact hA)
  simp only [Function.update_self,source_local D _ e] at hh
  exact hh

theorem mixed_identification {G : Mat J → Mat J}
    (he : ∀ B : Mat J,IsHermitian B → G B=coefficient D B V ∅)
    (l : List ι) (hl : l.Nodup) (h : IsHermitian B) :
    mixed V G l B=coefficient D B V l.toFinset := by
  induction l generalizing B with
  | nil => exact he B h
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hn : i∉l.toFinset := by simpa using hi
    have hd {A : Mat J} (ha : IsHermitian A) :
        deriv (fun r : ℝ => mixed V G l (B+r • A)) 0 =
          coefficient D B (Function.update V i A) (insert i l.toFinset) := by
      have heq (r : ℝ) := ih hl (real_vary h ha r)
      simp_rw [heq]
      exact (single_label D V hn h ha).deriv
    rw [mixed,List.toFinset_cons,hd (cos_hermitian _),hd (sin_hermitian _)]
    exact (polarization D h (Finset.mem_insert_self i l.toFinset)).symm

theorem mixed_heat (l : List ι) (hl : l.Nodup) (h : IsHermitian B) :
    mixed V (fun A => NormedSpace.exp ℂ (-(A*A))) l B=
      coefficient .closed B V l.toFinset :=
  mixed_identification .closed V (fun _ h => (heat_zero h V).symm) l hl h

end UV.PairPlane.Diagonal

end

/-! The heat jet integrated over the whole positive time axis on a
finite Fourier section. The square-root factors are derivatives of
the dimensionless Dirac operator, including repeated directions. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    (V : ι → Mat J) (S : Finset ι) (h : IsHermitian B)

omit [Fintype J] [DecidableEq J] in
theorem hermitian_scale (h : IsHermitian B) (r : ℝ) : IsHermitian (r • B) := by
  change star (r • B)=_
  rw [star_smul,star_trivial,show star B=B from h]

include h
theorem response_scale_cont (z : Line) (cs : List Bool) :
    Continuous (fun t : ℝ => response z (t • B) V cs S) := by
  induction cs,S using jet_induct with
  | start S => simp only [response];exact continuous_const
  | stepper c cs S ih jf =>
    have hc : Continuous (fun t : ℝ => blockR (chooseLine z c) (t • B)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (block_vary (hermitian_scale h t) (chooseLine z c)
        ((hasDerivAt_id' t).smul_const B) rfl).continuousAt
    conv => arg 1;ext t;rw [response_cons]
    exact hc.mul (ih.add (continuous_finset_sum _ fun i hi => continuous_const.mul (jf i hi)))

variable [Nonempty J]
theorem closed_majorant (s : Bool) (w : ℝ) :
    ‖part .closed s B V S w‖≤costR w*costPacket V packet S := by
  simp only [part,mult,profile,base,zero_smul,ite_self,sub_zero,norm_smul]
  have hw : ‖weight (rim w s)‖ ≤ costR w := by
    simpa only [rim,point_re] using weight_bound _ (rim_mem w s)
  exact mul_le_mul hw (response_bound h V (w,s) packet S) (norm_nonneg _) (costR_pos _)

theorem closed_cont :
    Continuous (fun t : ℝ => coefficient .closed (t • B) V S) := by
  have hc (s) : Continuous (fun t : ℝ => ∫ w,part .closed s (t • B) V S w) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine continuousAt_of_dominated (bound:=fun w => costR w*costPacket V packet S)
      (.of_forall fun r => (part_cont .closed (hermitian_scale h r) V S s).aestronglyMeasurable)
      (.of_forall fun r => ae_of_all _ (closed_majorant V S (hermitian_scale h r) s))
      (costR_int.mul_const _) (ae_of_all _ fun w => ?_)
    exact (continuous_const.smul ((response_scale_cont V S h (w,s) packet).sub
      continuous_const)).continuousAt
  exact continuous_const.add (continuous_const.smul ((hc false).sub (hc true)))

theorem closed_cost :
    ‖coefficient .closed B V S‖≤‖denomC⁻¹‖*
      (2*((∫ w,costR w)*costPacket V packet S)) := by
  have hs (s) : ‖∫ w,part .closed s B V S w‖ ≤ (∫ w,costR w)*costPacket V packet S := by
    rw [←integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (part_int .closed h V S s).norm (costR_int.mul_const _)
        (closed_majorant V S h s))
  simp only [coefficient,origin,zero_smul,ite_self,zero_add,norm_smul]
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hs false) (hs true)))
    (norm_nonneg _)

end UV.PairPlane.Diagonal

end

/-! Absolute integration of a finite-section coefficient over proper
time. Bounds for the next derivative are global on the Hermitian
slice. No small-time cutoff enters. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {m L : ℝ} (d N : ℕ) {B : Mat J} (V : ι → Mat J) (S : Finset ι)

def massWeight (L m t : ℝ) := W d L t/(2*t)*Real.exp (-(m^2)*t)
def timeBill (L m t : ℝ) := massWeight d L m t*(Real.sqrt t)^N
def evolved (L m : ℝ) (B : Mat J) (t : ℝ) :=
  (massWeight d L m t:ℂ) • coefficient .closed (Real.sqrt t • B)
    (fun i => ((Real.sqrt t:ℝ):ℂ) • V i) S

theorem bill_meas (L m : ℝ) : Measurable (timeBill d N L m) := by
  have hw := W_measurable d L
  unfold timeBill massWeight
  fun_prop

theorem bill_int (hL : 0<L) (hm : 0<m) : Integrable (timeBill d N L m) dt := by
  refine ((cost_int d le_rfl hL hm).add (cost_int d (N:=N+2) (by omega) hL hm)).mono'
    (bill_meas _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  have hw := (W_le d hL ht').1
  have hh : 0≤massWeight d L m t := by unfold massWeight;positivity
  have he (n : ℕ) : cost d (n+2) L m t=massWeight d L m t*t^n := by
    rw [cost,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ ht'.ne')]
    rfl
  have h : (Real.sqrt t)^N ≤ 1+t^N := by
    rcases le_total t 1 with h|h
    · exact (pow_le_one₀ (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr h)).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg t) (Real.sqrt_le_iff.mpr ⟨ht'.le,by nlinarith⟩) _).trans
      (le_add_of_nonneg_left zero_le_one)
  simp only [Pi.add_apply,timeBill,Real.norm_of_nonneg (mul_nonneg hh (pow_nonneg
    (Real.sqrt_nonneg t) N)),he N,show cost d 2 L m t=massWeight d L m t from
      by simpa only [pow_zero,mul_one] using he 0]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h hh

theorem evolved_eq (L m : ℝ) (B : Mat J) (t : ℝ) :
    evolved d V S L m B t=(timeBill d S.card L m t:ℂ) •
      coefficient .closed (Real.sqrt t • B) V S := by
  rw [evolved,timeBill,Complex.ofReal_mul,Complex.ofReal_pow,MulAction.mul_smul]
  by_cases h : S=∅
  · subst S
    rw [Finset.card_empty,pow_zero,one_smul]
    congr 1
    exact source_local _ _ (by simp)
  rw [coefficient_scale _ _ h,Finset.prod_const]

variable [Nonempty J]
theorem evolved_meas (L m : ℝ) (h : IsHermitian B) :
    AEStronglyMeasurable (evolved d V S L m B) dt := by
  conv => arg 1;ext t;rw [evolved_eq]
  exact (Complex.continuous_ofReal.measurable.comp (bill_meas _ _ _ _)).aestronglyMeasurable.smul
    ((closed_cont V S h).comp Real.continuous_sqrt).aestronglyMeasurable

end UV.PairPlane.Diagonal

end

/-! Every finite-section jet is obtained by differentiating the
untruncated two-record heat functional on a physical Hermitian
slice. The integrable derivative majorant is independent of the
background. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m)
    (V : ι → Mat J) (S : Finset ι)

def dominator (L m t : ℝ) :=
  ‖timeBill d S.card L m t‖ * (‖denomC⁻¹‖*(2*((∫ w,costR w)*costPacket V packet S)))

omit [Nonempty J] in
include hL hm in
theorem dominator_int : Integrable (dominator d V S L m) dt :=
  (bill_int d _ hL hm).norm.mul_const _

variable {B : Mat J} (h : IsHermitian B)
include h
theorem evolved_bound (L m t : ℝ) :
    ‖evolved d V S L m B t‖≤dominator d V S L m t := by
  rw [evolved_eq,norm_smul,Complex.norm_real,dominator]
  exact mul_le_mul_of_nonneg_left (closed_cost V S (hermitian_scale h _)) (norm_nonneg _)

include hL hm in
theorem evolved_int : Integrable (evolved d V S L m B) dt :=
  (dominator_int d hL hm V S).mono' (evolved_meas d V S L m h)
    (ae_of_all _ (evolved_bound d V S h L m))

variable {i : ι} (hi : i∉S) (hv : IsHermitian (V i))
include hi hv

theorem evolved_step (L m t : ℝ) :
    HasDerivAt (fun r : ℝ => evolved d V S L m (B+r • V i) t)
      (evolved d V (insert i S) L m B t) 0 := by
  let u := Real.sqrt t
  let U : ι → Mat J := fun j => (u:ℂ) • V j
  have he : U i=u • V i := by
    ext p q
    simp [U,Complex.real_smul]
  have hU : IsHermitian (U i) := by rw [he];exact hermitian_scale hv _
  have hd := coefficient_step .closed (hermitian_scale h u) U S hi hU
  have hh (r : ℝ) : u • B+r • U i=u • (B+r • V i) := by
    rw [he,smul_comm r u,smul_add]
  simp_rw [hh] at hd
  exact hd.const_smul (massWeight d L m t:ℂ)

theorem evolved_line (L m t r : ℝ) :
    HasDerivAt (fun y : ℝ => evolved d V S L m (B+y • V i) t)
      (evolved d V (insert i S) L m (B+r • V i) t) r := by
  have hd := evolved_step d V S (real_vary h hv r) hi hv L m t
  have hd' : HasDerivAt (fun y : ℝ => evolved d V S L m (B+r • V i+y • V i) t)
      (evolved d V (insert i S) L m (B+r • V i) t) (r-r) := by rw [sub_self];exact hd
  have he (y : ℝ) : r+(y-r)=y := by abel
  simpa only [add_assoc,←add_smul,he] using HasDerivAt.comp_sub_const r r hd'

include hL hm in
theorem duration_step :
    HasDerivAt (fun r : ℝ => ∫ t,evolved d V S L m (B+r • V i) t ∂dt)
      (∫ t,evolved d V (insert i S) L m B t ∂dt) 0 := by
  have hB (r : ℝ) := real_vary h hv r
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r => evolved d V S L m (B+r • V i))
    (F':=fun r => evolved d V (insert i S) L m (B+r • V i))
    (μ:=dt) (x₀:=0) (bound:=dominator d V (insert i S) L m) zero_lt_one
    (.of_forall fun r => evolved_meas d V S L m (hB r))
    (evolved_int d hL hm V S (hB 0))
    (evolved_meas d V _ L m (hB 0))
    (ae_of_all _ fun t r _ => evolved_bound d V _ (hB r) L m t)
    (dominator_int d hL hm V _)
    (ae_of_all _ fun t r _ => evolved_line d V S h hi hv L m t r)).2
  simpa only [zero_smul,add_zero] using hh

end UV.PairPlane.Diagonal

end

/-! Two opposite plane transfers with fixed unit directions. The
proper graph, divided by the Maxwell square, extends continuously
to zero on each ray. No projector is evaluated by a limiting choice
on an exceptional internal set of positive measure. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E Bool) → Ω → ℂ} {L : ℝ}
    (e u v : Direction)

def opposite (e : Direction) : Direction := ⟨-e.val,by rw [norm_neg,e.property]⟩

def beam (r : ℝ) : Data Bool :=
  (fun j => if j then v else u,fun j => if j then opposite e else e,fun _ => r)

theorem beam_cont : Continuous (beam e u v) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun _ => continuous_id))

theorem beam_momenta (r : ℝ) :
    transfers (beam e u v r) false = r • e.val ∧
    transfers (beam e u v r) true = -(r • e.val) ∧ ‖r • e.val‖^2 = r^2 := by
  refine ⟨rfl,?_,by rw [norm_smul,e.property,mul_one,Real.norm_eq_abs,sq_abs]⟩
  exact smul_neg r e.val

theorem beam_probes (L : ℝ) : Continuous (fun r => probes T L (beam e u v r)) := by
  refine continuous_finset_prod _ (fun i _ => (shell_cont T L).comp ?_)
  change Continuous (fun r => r • (if i then opposite e else e).val)
  exact continuous_id.smul continuous_const

def Quadratic (f : ℝ → ℂ) :=
  ∃ g : RayValue,∀ r : ℝ,f r=(r:ℂ)^2*g.val r

theorem soft_limit (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {d : ℝ → Fin n → OSFourSpace} (hd : Continuous d) :
    Quadratic (fun r => ∫ p,density T R a b L F (fun _ => true) maxwell
      (beam e u v r) (d r) p ∂(freeMeasure R).prod ν) := by
  have hq := graph_limit T R a b hL h hc hg (beam_cont e u v).continuousAt hd
  refine ⟨⟨fun r => probes T L (beam e u v r) * (∫ p,
    graph T R a b L F (fun _ _ => 1) (beam e u v r) (d r) p ∂(freeMeasure R).prod ν),
    (beam_probes T e u v L).continuousAt.mul hq⟩,fun r => ?_⟩
  dsimp only
  rw [closed_formula,integral_const_mul,Fintype.prod_bool]
  simp only [beam,lengthAt,Complex.ofReal_mul]
  ring

theorem quadratic_limit {f : ℝ → ℂ} (h : Quadratic f) :
    f 0=0 ∧ ∃ z : ℂ,Tendsto (fun r : ℝ => f r/(r:ℂ)^2) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨by simp [hg],g.val 0,?_⟩
  have hc : ContinuousAt g.val 0 := g.property
  apply (hc.continuousWithinAt (s:=Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hg,mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (mem_Ioi.mp hr))))]

end UV.PairPlane.Diagonal

end

/-! Finite sums of graph contractions remain quadratic. They can be
assembled at any order into the transverse Maxwell inverse, without
assuming the different perturbative matrices commute. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

theorem local_sum {ι : Type} (U : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ e∈U,ContinuousAt (f e) 0) : ContinuousAt (fun r => ∑ e∈U,f e r) 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact continuousAt_const
  | @insert e S he ih =>
    simp only [Finset.sum_insert he]
    exact (h e (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem quadratic_sum {ι : Type} [Fintype ι] (c : ι → ℂ) {f : ι → ℝ → ℂ}
    (h : ∀ i,Quadratic (f i)) : Quadratic (fun r => ∑ i,c i*f i r) := by
  choose g hg using h
  have hc (i) : ContinuousAt (g i).val 0 := (g i).property
  let q := fun r => ∑ i,c i*(g i).val r
  have ht : ContinuousAt q 0 := by
    unfold q
    exact local_sum (f:=fun i r => c i * (g i).val r) Finset.univ (fun i _ => continuousAt_const.mul (hc i))
  refine ⟨⟨q,ht⟩,fun r => ?_⟩
  change _=(r:ℂ)^2*∑ i,c i*(g i).val r
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hg i];ring

theorem massless (selfEnergy : ℕ → Fin 3 → Fin 3 → ℝ → ℂ)
    (h : ∀ n i j,Quadratic (selfEnergy n i j)) :
    ∃ J : ℕ → Transverse,
      (∀ n i j r,selfEnergy n i j r=(r:ℂ)^2*(J n i j).val r) ∧
      treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      (∀ i,(diagonalResidue J 0 i i).val 0=1) ∧
      ∀ n i j,Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r)
        (𝓝[>] 0) (𝓝 ((diagonalResidue J n i j).val 0)) := by
  choose g hg using h
  let J := fun n => Matrix.of (g n)
  exact ⟨J,hg,(formal_inverse J).1,(formal_inverse J).2.1,tree_residue J,pole_limit J⟩

end UV.PairPlane.Diagonal

end

/-! The physical graph is a product of complete integrated source
coefficients, multiplied by the Maxwell contractions and external
readouts. The rooted density recovers that product by integrating
just its auxiliary and charged variables, at every photon routing. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {E X V δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype δ] {n : ℕ} {A : E → Fin n → ℝ}
  (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (R : WilsonIncidenceBasis A)
  (a b : E → Direction) {L m : ℝ}
  (d : ℕ) (hL : 0<L) (hm : 0<m) (P : V → Spin →L[ℂ] ℂ)
  (home : Leg E X → V) (s : V → Bool)

def physical (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace) (z : Chords R) :=
  let q := R.flow β z
  probes T L x * ((∏ e,(D (q e):ℂ)*link T L (a e) (b e) (q e))*
    productValue d hL hm P home s (sockets a b x q) p)

abbrev Model (E X V : Type) (s : V → Bool) :=
  Data (Leg E X) × (V → Momentum) → Charges s → ℂ

def fixedEnds (F : Model E X V s) (p : V → Momentum) (y : Data (Leg E X)) := F (y,p)

variable {F : Model E X V s}
    (h : realizesAll d hL hm P home s F)

include h
theorem endpoint_bound (p : V → Momentum) :
    Bound (chargedMeasure s) (fixedEnds s F p) :=
  bound_pull h.1 (measurable_id.prodMk measurable_const)

theorem fixed_limit (hc : ∀ v,s v=true) (p : V → Momentum) :
    Limit (chargedMeasure s) (fixedEnds s F p) := by
  have ht := h.2.1 hc
  unfold Limit at ht
  exact ht.comp (show Continuous (fun x : Data (Leg E X) => (x,p)) by fun_prop)

theorem assemble_value (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace) (z : Chords R) :
    physical T R a b d hL hm P home s D x p β z =
      ∫ y,density T R a b L (fixedEnds s F p) (s ∘ home) D x β (z,y) ∂chargedMeasure s := by
  simp only [physical,density,h.2.2,factors,Function.comp_apply,integral_const_mul,fixedEnds]
  ring

theorem assemble_int (D : OSFourSpace → ℝ) (x : Data X) (p : V → Momentum)
    (β : Fin n → OSFourSpace)
    (hi : Integrable (density T R a b L (fixedEnds s F p) (s ∘ home) D x β)
      ((freeMeasure R).prod (chargedMeasure s))) :
    Integrable (physical T R a b d hL hm P home s D x p β) (freeMeasure R) ∧
      (∫ z,physical T R a b d hL hm P home s D x p β z ∂freeMeasure R)=
        ∫ w,density T R a b L (fixedEnds s F p) (s ∘ home) D x β w
          ∂(freeMeasure R).prod (chargedMeasure s) := by
  have he := funext (assemble_value T R a b d hL hm P home s h D x p β)
  rw [he,integral_prod _ hi]
  exact ⟨hi.integral_prod_left,rfl⟩

end UV.PairPlane.Diagonal

end

/-! Rooted joint absolute convergence and soft behavior for the actual
closed coefficients. The mixed result admits the prescribed infrared
regularization of open charged states only in the photon factor. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {E X V δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype δ] {n : ℕ} {A : E → Fin n → ℝ}
  (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (R : WilsonIncidenceBasis A)
  (a b : E → Direction) {L m : ℝ}
  (d : ℕ) (hL : 0<L) (hm : 0<m) (P : V → Spin →L[ℂ] ℂ)
  (home : Leg E X → V) (s : V → Bool)

def Rooted (D : OSFourSpace → ℝ) :=
  ∃ F : Model E X V s, realizesAll d hL hm P home s F ∧
    ∀ x p β,Integrable (density T R a b L (fixedEnds s F p) (s ∘ home) D x β)
        ((freeMeasure R).prod (chargedMeasure s)) ∧
      Integrable (physical T R a b d hL hm P home s D x p β) (freeMeasure R) ∧
      (∫ z,physical T R a b d hL hm P home s D x p β z ∂freeMeasure R)=
        ∫ w,density T R a b L (fixedEnds s F p) (s ∘ home) D x β w
          ∂(freeMeasure R).prod (chargedMeasure s)

theorem mixed_graphs (hn : ∀ v,enough (s v) (labels home v))
    {D : OSFourSpace → ℝ} {C : ℝ} (hD : IRBound D C) :
    Rooted T R a b d hL hm P home s D := by
  obtain ⟨F,h⟩ := completion d hL hm P home s hn
  refine ⟨F,h,fun x p β => ?_⟩
  have hi := open_graph T R a b hL (endpoint_bound d hL hm P home s h p) (s ∘ home) hD x β
  exact ⟨hi,assemble_int T R a b d hL hm P home s h D x p β hi⟩

theorem maxwell_graphs (hn : ∀ v,2≤(labels home v).card) :
    Rooted T R a b d hL hm P home (fun _ => true) maxwell := by
  obtain ⟨F,h⟩ := completion d hL hm P home (fun _ => true) hn
  refine ⟨F,h,fun x p β => ?_⟩
  have hi := closed_graph T R a b hL (endpoint_bound d hL hm P home _ h p) x β
  exact ⟨hi,assemble_int T R a b d hL hm P home _ h maxwell x p β hi⟩

theorem proper_graphs (home : Leg E Bool → V) (hn : ∀ v,2≤(labels home v).card)
    (e u v : Direction) (p : V → Momentum) {β : ℝ → Fin n → OSFourSpace}
    (hg : ProperGraph A) (hb : Continuous β) :
    Quadratic (fun r => ∫ z,physical T R a b d hL hm P home (fun _ => true) maxwell
      (beam e u v r) p (β r) z ∂freeMeasure R) := by
  obtain ⟨F,h,hj⟩ := maxwell_graphs T R a b d hL hm P home hn
  have he (r : ℝ) := (hj (beam e u v r) p (β r)).2.2
  simp_rw [he]
  exact soft_limit T R a b e u v hL (endpoint_bound d hL hm P home _ h p)
    (fixed_limit d hL hm P home _ h (fun _ => rfl) p) hg hb

end UV.PairPlane.Diagonal

end

/-! Grounded incidence routing imposes the original transfers,
including a prescribed column increment for each open chain. The
last balance equation follows from total momentum conservation. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E X : Type} [Fintype E] [DecidableEq E] [Fintype X] {n : ℕ}
    (src dst : E → Option (Fin n)) (ext : X → Option (Fin n))
    (R : WilsonIncidenceBasis (groundedNetworkIncidence src dst).row)
    (a b : E → Direction) (x : Data X)

def attachLeg : Leg E X → Option (Fin n) :=
  Sum.elim ext (fun j => if j.2 then src j.1 else dst j.1)

def imbalance (y : Option (Fin n)) := ∑ i,if ext i=y then transfers x i else 0
def loads (J : Option (Fin n) → Momentum) (v : Fin n) := J (some v)-imbalance ext x (some v)
def incoming (q : E → Momentum) (v : Option (Fin n)) :=
  ∑ i∈labels (attachLeg src dst ext) v,transfers (sockets a b x q) i

omit [DecidableEq E] in
theorem at_node (q : E → Momentum) (v : Fin n) :
    incoming src dst ext a b x q (some v) =
      imbalance ext x (some v)+∑ e,groundedNetworkIncidence src dst e v • q e := by
  rw [incoming,labels,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [attachLeg,Sum.elim_inl,Sum.elim_inr,socket_external,socket_internal,
    Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,orient]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : src j=some v <;> by_cases k : dst j=some v <;>
    simp [groundedNetworkIncidence,h,k]

omit [DecidableEq E] in
theorem node_total (q : E → Momentum) :
    (∑ v,incoming src dst ext a b x q v)=∑ i,transfers x i := by
  unfold incoming labels
  rw [Finset.sum_fiberwise,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [socket_external,socket_internal,Fintype.sum_bool,orient,
    Bool.false_eq_true,if_false,if_true,neg_add_cancel,Finset.sum_const_zero,add_zero]

theorem node_flow (β : Fin n → Momentum) (z : Chords R) (v : Fin n) :
    (∑ e,groundedNetworkIncidence src dst e v • R.flow β z e)=β v := by
  ext k
  have he := congrFun (R.balance β z k) v
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply] at he
  change (EuclideanSpace.proj (𝕜:=ℝ) k) (∑ e,groundedNetworkIncidence src dst e v • R.flow β z e)=_
  rw [map_sum]
  apply Eq.trans _ he
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem all_balances (J : Option (Fin n) → Momentum)
    (hJ : ∑ v,J v=∑ i,transfers x i) (z : Chords R) (v : Option (Fin n)) :
    incoming src dst ext a b x (R.flow (loads ext x J) z) v=J v := by
  have e (v : Fin n) : incoming src dst ext a b x
      (R.flow (loads ext x J) z) (some v)=J (some v) := by
    rw [at_node,node_flow,loads]
    abel
  cases v
  · have ht := (node_total src dst ext a b x (R.flow (loads ext x J) z)).trans hJ.symm
    rw [Fintype.sum_option,Fintype.sum_option] at ht
    simp_rw [e] at ht
    exact add_right_cancel ht
  · exact e _

end UV.PairPlane.Diagonal

end

/-! Pass directly from graph connectivity after each edge deletion to
regularity almost everywhere in the chord momenta. Parallel edges
and loops remain separate incidence labels. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] {n : ℕ} (src dst : E → Option (Fin n))

def connectedAfter (e : E) :=
  ∃ G' : SimpleGraph (Option (Fin n)),G'.Connected ∧
    NetworkOrientationCovers G' (fun j : {j : E // j≠e} => src j) (fun j => dst j)

theorem no_bridges [DecidableEq E] (h : ∀ e,connectedAfter src dst e) :
    ProperGraph (groundedNetworkIncidence src dst).row := by
  intro e
  obtain ⟨G',hc,ho⟩ := h e
  exact wilson_incidence_nonbridge src dst e G' hc ho

theorem ir_exact {r : ℝ} {q : OSFourSpace} (hq : r≤‖q‖) : cap r q=(‖q‖^2)⁻¹ := by
  rw [cap,max_eq_right hq]

end UV.PairPlane.Diagonal

end

/-! The integrated unmarked section recovers Φ of the physical
square. Evaluate on the fixed eigenbasis of the background rather
than choosing a new basis for every duration. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B) {L a : ℝ} (d : ℕ) (V : ι → Mat J)

omit [Fintype J] [DecidableEq J] in
theorem real_matrix (r : ℝ) (A : Mat J) : (r:ℂ) • A=r • A := by
  ext i j
  simp [Complex.real_smul]

theorem scaled_diagonal (r : ℝ) :
    r • B=diagMap h (fun i => (r:ℂ)*h.eigenvalues i) := by
  rw [←real_matrix,←diag_smul,←diag_matrix h]

theorem scaled_heat (V : ι → Mat J) (r : ℝ) :
    coefficient .closed (r • B) V ∅ =
      diagMap h (fun i => (Real.exp (-((r*h.eigenvalues i)^2)):ℂ)) := by
  rw [heat_zero (hermitian_scale h r)]
  have he : -((r • B)*(r • B))=(rotation h).val*
      diagonal (fun i => -(((r*h.eigenvalues i:ℝ):ℂ)^2))*((rotation h)⁻¹).val := by
    rw [scaled_diagonal h r,diag_mul]
    simp only [Complex.ofReal_mul,sq,diagMap,←Matrix.diagonal_neg,mul_neg,neg_mul]
  rw [he,NormedSpace.exp_units_conj,Matrix.exp_diagonal,diagMap]
  congr 3
  funext i
  simp only [Pi.coe_exp,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.exp_eq_exp_ℂ]

theorem at_duration (L a : ℝ) {t : ℝ} (ht : 0<t) :
    evolved d V ∅ L (2*a) (a • B) t =
      diagMap h (fun i => ((1/2*proper d L (physicalSquare a (h.eigenvalues i)) t:ℝ):ℂ)) := by
  rw [evolved,smul_smul,scaled_heat h,diag_smul]
  congr 1
  funext i
  rw [←Complex.ofReal_mul]
  congr 1
  rw [massWeight,mul_assoc,←Real.exp_add,proper]
  have e : -(2*a)^2*t+ -((Real.sqrt t*a*h.eigenvalues i)^2)=
      -physicalSquare a (h.eigenvalues i)*t := by
    rw [physicalSquare,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ht.le]
    ring
  rw [e]
  ring

theorem heat_integral (hL : 0<L) (ha : 0<a) :
    (∫ t,evolved d V ∅ L (2*a) (a • B) t ∂dt)=
      diagMap h (fun i => ↑(Phi d L (physicalSquare a (h.eigenvalues i)))) := by
  let f := fun i t => ((1/2*proper d L (physicalSquare a (h.eigenvalues i)) t:ℝ):ℂ)
  have hi (i) : Integrable (f i) dt :=
    ((proper_int d hL (positive_mass ha _)).const_mul (1/2:ℝ)).ofReal
  have eq (i) : (∫ t,f i t ∂dt)=↑(Phi d L (physicalSquare a (h.eigenvalues i))) := by
    unfold f
    rw [integral_complex_ofReal,integral_const_mul,proper_eq d hL (positive_mass ha _)]
  apply Eq.trans (b:=∫ t,diagMap h (fun i => f i t) ∂dt)
  · exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => at_duration h d V L a ht))
  simp_rw [finite_spectrum h]
  rw [integral_finset_sum _ (fun i _ => (hi i).smul_const (projection h i))]
  simp only [integral_smul_const,eq]

end UV.PairPlane.Diagonal

end

/-! Exact finite-background relation between the kinetic determinant,
the open inverse and the integrated closed sector. The constant
term depends on the dimension and drops out on subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B) {L a : ℝ} (d : ℕ) (V : ι → Mat J)

theorem det_diag (f : J → ℂ) :
    (diagMap h f).det=∏ i,f i := by
  have he := congrArg Matrix.det (Units.mul_inv (rotation h))
  rw [Matrix.det_mul,Matrix.det_one] at he
  rw [diagMap,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_right_comm,
    he,one_mul]

theorem trace_diag (f : J → ℂ) :
    Matrix.trace (diagMap h f)=∑ i,f i := by
  rw [diagMap,Matrix.trace_mul_comm,←Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,
    Matrix.trace_diagonal]

def kineticMatrix (L a : ℝ) := diagMap h (fun i => kinetic d L a (h.eigenvalues i))
def closedAction (L m : ℝ) (B : Mat J) := ∫ t,evolved d V ∅ L m B t ∂dt

theorem determinant_source (hL : 0<L) (ha : 0<a) :
    kineticMatrix h d L a * coefficient (.charged _ (open_frame d hL ha)) B V ∅=1 ∧
    Real.log ‖(kineticMatrix h d L a).det‖=
      Fintype.card J * (-Real.log L)-(Matrix.trace (closedAction d V L (2*a) (a • B))).re := by
  refine ⟨inverse_operator h V d hL ha,?_⟩
  have hn (i : J) : ‖kinetic d L a (h.eigenvalues i)‖≠0 :=
    norm_ne_zero_iff.mpr (left_ne_zero_of_mul ((inverse_exact d hL ha (h.eigenvalues i)).trans_ne
      one_ne_zero))
  rw [kineticMatrix,det_diag,norm_prod,Real.log_prod _ _ (fun i _ => hn i),closedAction,
    heat_integral h d V hL ha,trace_diag,Complex.re_sum]
  simp only [bare_log d hL ha,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Complex.ofReal_re]

end UV.PairPlane.Diagonal

end

/-! All mixed variations of the integrated determinant source.
First vary Hermitian backgrounds on the real axis. Complex plane
waves then follow from the two Hermitian components at each label. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m)
    {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)

theorem evolved_local (L m : ℝ) {U : ι → Mat J} {S : Finset ι} (he : ∀ i∈S,V i=U i) :
    evolved d V S L m B=evolved d U S L m B := by
  funext t
  rw [evolved_eq,evolved_eq,source_local .closed V he]

variable [Nonempty J]
include h
theorem evolved_polar (L m : ℝ) {S : Finset ι} {i : ι} (hi : i∈S) (t : ℝ) :
    evolved d V S L m B t=evolved d (Function.update V i (cosPart (V i))) S L m B t+
      Complex.I • evolved d (Function.update V i (sinPart (V i))) S L m B t := by
  simp only [evolved_eq]
  rw [polarization .closed (hermitian_scale h _) (V:=V) hi,smul_add,smul_comm _ Complex.I]

include hL hm
theorem evolved_variation {S : Finset ι} {i : ι} (hi : i∉S)
    {A : Mat J} (hA : IsHermitian A) :
    HasDerivAt (fun r : ℝ => ∫ t,evolved d V S L m (B+r • A) t ∂dt)
      (∫ t,evolved d (Function.update V i A) (insert i S) L m B t ∂dt) 0 := by
  have e (j) (hj : j∈S) : Function.update V i A j=V j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  have hh := duration_step d hL hm (Function.update V i A) S h hi
    (by rw [Function.update_self];exact hA)
  simp only [Function.update_self,evolved_local d _ _ _ e] at hh
  exact hh

theorem mixed_action (l : List ι) (hl : l.Nodup) :
    mixed V (closedAction d V L m) l B=(∫ t,evolved d V l.toFinset L m B t ∂dt) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hn : i∉l.toFinset := by simpa using hi
    have hd {A : Mat J} (ha : IsHermitian A) :
        deriv (fun r : ℝ => mixed V (closedAction d V L m) l (B+r • A)) 0 =
          (∫ t,evolved d (Function.update V i A) (insert i l.toFinset) L m B t ∂dt) := by
      have heq (r : ℝ) := ih (real_vary h ha r) hl
      simp_rw [heq]
      exact (evolved_variation d hL hm h V hn ha).deriv
    rw [mixed,List.toFinset_cons,hd (cos_hermitian _),hd (sin_hermitian _)]
    have hp := evolved_polar d h V L m (Finset.mem_insert_self i l.toFinset)
    simp_rw [hp]
    have hi : Integrable (fun t => Complex.I • evolved d (Function.update V i (sinPart (V i)))
        (insert i l.toFinset) L m B t) dt :=
      (evolved_int d hL hm (Function.update V i (sinPart (V i))) (insert i l.toFinset) h).smul Complex.I
    rw [integral_add (evolved_int d hL hm _ _ h) hi,integral_smul]

end UV.PairPlane.Diagonal

end

/-! The row transfer is the column increment, hence the negative
of the physical incoming Fourier exponent. Its scale changes both
momenta of every plane vertex at once. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    {p : K → Momentum} {S : Finset ι} {i j : K} (u q : ι → Momentum) {r : ℝ}

omit [Fintype K] in
theorem unit_grid (p : K → Momentum) (r : ℝ) :
    grid (fun i => r • p i)=r • grid p := by
  ext i j
  by_cases he : i.1=j.1
  · simp only [grid,Matrix.of_apply,if_pos he,diracSlash_real_smul,Matrix.smul_apply,
      Complex.real_smul,smul_eq_mul]
  · simp [grid,he]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
theorem unit_wave (p : K → Momentum) (hr : r≠0) :
    waves (fun i => r • p i) u (fun a => r • q a)=waves p u q := by
  funext a
  ext i j
  simp only [waves,vertex,Matrix.of_apply,←smul_add,smul_right_inj hr]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
theorem scaled_sites (hc : Contains p q i S) (r : ℝ) :
    Contains (fun j => r • p j) (fun a => r • q a) i S := by
  intro T hT
  obtain ⟨j,hj⟩ := hc T hT
  exact ⟨j,by dsimp only;rw [hj,smul_add,Finset.smul_sum]⟩

theorem scaled_row (D : Rule) (hs : S≠∅) (hr : r≠0) (hp : Function.Injective p)
    (hc : Contains p q i S) (he : p j=p i+∑ k∈S,q k) :
    slot (coefficient D (r • grid p) (fun k => (r:ℂ) • waves p u q k) S) i j =
      (r:ℂ)^S.card • rowValue D u (fun k => r • q k) S (r • p i) := by
  have hp' : Function.Injective (fun j => r • p j) :=
    fun _ _ h => hp ((smul_right_inj hr).mp h)
  have hd := transport D u _ hs hp' (scaled_sites q hc r) (j:=j)
    (by rw [he,smul_add,Finset.smul_sum])
  rw [unit_grid,unit_wave u q p hr] at hd
  rw [coefficient_scale D _ hs,Finset.prod_const,←project_eq,map_smul,project_eq,hd]

theorem heat_row (d : ℕ) (L m : ℝ) {t : ℝ} (ht : 0<t) (x : Data ι) (hs : S≠∅)
    (hp : Function.Injective p) (hc : Contains p (transfers x) i S)
    (he : (∑ k∈S,transfers x k)=0) :
    slot (evolved d (waves p (pol x) (transfers x)) S L m (grid p) t) i i =
      timeBill d S.card L m t • chargeRow S x t (Real.sqrt t • p i) := by
  rw [evolved,←project_eq,map_smul,project_eq,scaled_row _ _ _ hs
    (Real.sqrt_pos.mpr ht).ne' hp hc (by rw [he,add_zero]),smul_smul,timeBill,
    ←Complex.ofReal_pow,←Complex.ofReal_mul,real_spin]
  rfl

end UV.PairPlane.Diagonal

end

/-! Exact four-dimensional change of variables for the fixed-time
unrooted coefficient. Only the representation after diagonal
subtraction is asserted to have a jointly integrable absolute value. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ} (S : Finset ι)

def unscaled (d : ℕ) (L m : ℝ) (x : Data ι) (t : ℝ) (p : Momentum) :=
  timeBill d S.card L m t • chargeRow S x t (Real.sqrt t • p)

theorem physical_row (d : ℕ) (L m : ℝ) (x : Data ι) (ht : 0<t) :
    Integrable (unscaled S d L m x t) ∧
    (∫ p,unscaled S d L m x t p)=charged d L m S x t := by
  obtain ⟨_,_,h⟩ := closed_rows S
  have hi := (integrable_comp_smul_iff volume (chargeRow S x t)
    (Real.sqrt_pos.mpr ht).ne').mpr (h x t).1
  refine ⟨hi.smul (timeBill d S.card L m t),?_⟩
  unfold unscaled
  rw [integral_smul,Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=Real.sqrt_nonneg _),
    smul_smul,charged]
  have he : Real.sqrt t ^ Module.finrank ℝ Momentum=t^2 := by
    rw [finrank_euclideanSpace_fin,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]
  rw [he,timeBill,massWeight,physicalCost,div_eq_mul_inv _ (t^2)]

end UV.PairPlane.Diagonal

end

/-! Testing an open component between two square-integrable wave
packets. The shift from row to column uses the total original
transfer at that vertex. The bound is uniform in that shift. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} (S : Finset ι) (f g : Momentum → ℂ)

def PacketTest (f : Momentum → ℂ) :=
  Measurable f ∧ Integrable (fun p => ‖f p‖^2)

def offsetAt (x : Data ι) := ∑ i∈S,transfers x i
def endpointPair (x : Data ι) (p : Momentum) := f p * g (p+offsetAt S x)

theorem test_bound (hf : PacketTest f) (hg : PacketTest g) :
    Bound volume (endpointPair S f g) := by
  have hc : Measurable (offsetAt S) := by
    unfold offsetAt transfers lengthAt direction
    fun_prop
  have he : Measurable (Function.uncurry (endpointPair S f g)) :=
    (hf.1.comp measurable_snd).mul (hg.1.comp (measurable_snd.add (hc.comp measurable_fst)))
  refine ⟨he,(∫ p,‖f p‖^2)+(∫ p,‖g p‖^2),add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),fun x => ?_⟩
  have hi := hg.2.comp_add_right (offsetAt S x)
  have hj := hf.2.add hi
  have hb (p) : ‖endpointPair S f g x p‖ ≤ ‖f p‖^2+‖g (p+offsetAt S x)‖^2 := by
    rw [endpointPair,norm_mul]
    nlinarith [sq_nonneg (‖f p‖-‖g (p+offsetAt S x)‖),sq_nonneg ‖f p‖,
      sq_nonneg ‖g (p+offsetAt S x)‖]
  have hit := hj.mono' (he.comp ((show Measurable (fun _ : Momentum => x) from measurable_const).prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hit,(integral_mono hit.norm hj hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.2 hi,integral_add_right_eq_self (fun p => ‖g p‖^2)]

def testMeasure (s : Bool) : Measure Momentum :=
  if s then Measure.dirac 0 else volume

instance testSigma (s : Bool) : SigmaFinite (testMeasure s) := by
  cases s
  · exact inferInstanceAs (SigmaFinite (volume (α:=Momentum)))
  · exact inferInstanceAs (SigmaFinite (Measure.dirac (0:Momentum)))

def testFactor (s : Bool) (x : Data ι) (p : Momentum) :=
  if s then 1 else endpointPair S f g x p

theorem each_test (s : Bool) (ht : s=false → PacketTest f ∧ PacketTest g) :
    Bound (testMeasure s) (testFactor S f g s) := by
  cases s
  · exact test_bound S f g (ht rfl).1 (ht rfl).2
  · refine ⟨measurable_const,1,zero_le_one,fun x => ?_⟩
    simp [testFactor,testMeasure]
    exact integrable_const (1:ℂ)

end UV.PairPlane.Diagonal

end

/-! Combine two absolute bounds in succession. Endpoints, the
spectral variable and the proper times all remain under the norm. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure Y} {ν : Measure Ω} [SFinite μ] [SFinite ν]
    {H : X → Y → ℂ} {F : X × Y → Ω → ℂ}

def compose (H : X → Y → ℂ) (F : X × Y → Ω → ℂ) (x : X) (z : Y × Ω) :=
  H x z.1*F (x,z.1) z.2

theorem compose_bound (hh : Bound μ H) (hf : Bound ν F) :
    Bound (μ.prod ν) (compose H F) := by
  obtain ⟨hm,A,ha,h⟩ := hh
  obtain ⟨fm,B,hb,g⟩ := hf
  refine ⟨?_,A*B,mul_nonneg ha hb,fun x => ?_⟩
  · exact (hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (fm.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  have hx : Measurable (H x) :=
    hm.comp ((show Measurable (fun _ : Y => x) from measurable_const).prodMk measurable_id)
  have hi : Integrable (compose H F x) (μ.prod ν) :=
    sew_int ⟨fm,B,hb,g⟩ (g:=fun y => (x,y)) (measurable_const.prodMk measurable_id)
      hx (h x).1
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  refine (integral_mono hi.norm.integral_prod_left ((h x).1.norm.mul_const B) ?_).trans ?_
  · intro y
    simp only [compose,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (g (x,y)).2 (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h x).2 hb

end UV.PairPlane.Diagonal

end

/-! Joint absolute convergence with a pair of tests per open chain.
No new independent charged circulation is assigned to that chain.
The test norm is uniform in its total momentum transfer. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {E X V δ : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype δ] {n : ℕ} {A : E → Fin n → ℝ}
  (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (R : WilsonIncidenceBasis A)
  (a b : E → Direction) {L m : ℝ}
  (d : ℕ) (hL : 0<L) (hm : 0<m) (P : V → Spin →L[ℂ] ℂ)
  (home : Leg E X → V) (s : V → Bool) (f g : V → Momentum → ℂ)

def tests := assemble (fun v => testFactor (labels home v) (f v) (g v) (s v))

abbrev testMeasures := Measure.pi (fun v => testMeasure (s v))

theorem packets (hn : ∀ v,enough (s v) (labels home v))
    (ht : ∀ v,s v=false → PacketTest (f v) ∧ PacketTest (g v))
    {D : OSFourSpace → ℝ} {C : ℝ} (hD : IRBound D C) :
    ∃ F,realizesAll d hL hm P home s F ∧
      ∀ x β,Integrable (density T R a b L (compose (tests home s f g) F)
        (s ∘ home) D x β) ((freeMeasure R).prod ((testMeasures s).prod (chargedMeasure s))) := by
  obtain ⟨F,h⟩ := completion d hL hm P home s hn
  have hb : Bound (testMeasures s) (tests home s f g) :=
    vertex_bound (fun v => each_test (labels home v) (f v) (g v) (s v) (ht v))
  exact ⟨F,h,open_graph T R a b hL (compose_bound hb h.1) _ hD⟩

end UV.PairPlane.Diagonal

end

/-! Identify the same labelled coefficient with the physical open
inverse on every sufficiently large finite section. All source
derivatives are taken on matrix backgrounds before evaluating the
Fourier entries. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
   (V : ι → Mat J) (r : ℝ)

omit [Fintype J] [DecidableEq J] in
theorem scaled_cos (A : Mat J) : cosPart ((r:ℂ) • A)=r • cosPart A := by
  rw [real_matrix,cosPart,cosPart,star_smul,star_trivial,←smul_add,smul_comm]

omit [Fintype J] [DecidableEq J] in
theorem scaled_sin (A : Mat J) : sinPart ((r:ℂ) • A)=r • sinPart A := by
  rw [real_matrix,sinPart,sinPart,star_smul,star_trivial,←smul_sub,smul_comm]

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
theorem mixed_scale (G : Mat J → Mat J) (l : List ι) (B : Mat J) :
    mixed V (fun A => G (r • A)) l B=
      mixed (fun i => (r:ℂ) • V i) G l (r • B) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    have e (C : Mat J) (t : ℝ) : r • (B+t • C)=r • B+t • r • C := by
      rw [smul_add,smul_comm r t]
    simp only [mixed,ih,scaled_cos,scaled_sin,e]

variable {a L : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a)

def openAction (B : Mat J) := coefficient (.charged _ (open_frame d hL ha))
    (a⁻¹ • B) (fun i => ((a:ℂ)⁻¹) • V i) ∅

theorem open_variation [Nonempty J] (l : List ι) (hl : l.Nodup)
    {B : Mat J} (h : IsHermitian B) :
    mixed V (openAction V d hL ha) l B=
      coefficient (.charged _ (open_frame d hL ha)) (a⁻¹ • B)
        (fun i => ((a:ℂ)⁻¹) • V i) l.toFinset := by
  let G := fun C => coefficient (.charged _ (open_frame d hL ha)) C
    (fun i => ((a:ℂ)⁻¹) • V i) ∅
  change mixed V (fun C => G (a⁻¹ • C)) l B=_
  rw [mixed_scale,Complex.ofReal_inv]
  exact mixed_identification _ _ (fun _ _ => rfl) l hl (hermitian_scale h _)

variable {K : Type} [Fintype K] [DecidableEq K]
theorem open_row (l : List ι) (hl : l.Nodup) (hs : l.toFinset≠∅)
    {p : K → Momentum} (hp : Function.Injective p) (x : Data ι) {i j : K}
    (hc : Contains p (transfers x) i l.toFinset)
    (he : p j=p i+∑ k∈l.toFinset,transfers x k) (P : Spin →L[ℂ] ℂ) :
    let U := waves p (pol x) (transfers x)
    P (slot (mixed U (openAction U d hL ha) l (grid p)) i j)=
      complete d hL ha P l.toFinset false (x,p i) := by
  letI : Nonempty K := ⟨i⟩
  dsimp only
  rw [open_variation _ d hL ha l hl (grid_hermitian p)]
  have h := scaled_row (pol x) (transfers x) (.charged _ (open_frame d hL ha)) hs
    (inv_ne_zero ha.ne') hp hc he
  rw [Complex.ofReal_inv] at h
  rw [h]
  rfl

end UV.PairPlane.Diagonal

end

/-! The finite physical heat variation and the continuum row agree
at every sufficiently large section. There is no uniform-section
limit under a divergent vacuum trace. Conservation refers to the
original momenta, before the diagonal subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m) (x : Data ι) (S : Finset ι)

omit [Fintype ι] in
theorem conserved_sites {p : K → Momentum} (hp : Function.Injective p)
    (hs : S≠∅) (hk : (∑ k∈S,transfers x k)=0)
    {i : K} (hc : Contains p (transfers x) i S) (t : ℝ) (ht : 0<t) (L m : ℝ) :
    let U := waves p (pol x) (transfers x)
    slot (evolved d U S L m (grid p) t) i i=unscaled S d L m x t (p i) :=
  heat_row d L m ht x hs hp hc hk

omit [Fintype ι] in
include hL hm in
theorem section_value (l : List ι) (hl : l.Nodup) (hs : l.toFinset≠∅)
    {p : K → Momentum} (hp : Function.Injective p) {i : K}
    (hc : Contains p (transfers x) i l.toFinset)
    (hk : (∑ k∈l.toFinset,transfers x k)=0) :
    let U := waves p (pol x) (transfers x)
    slot (mixed U (closedAction d U L m) l (grid p)) i i=
      ∫ t,unscaled l.toFinset d L m x t (p i) ∂dt := by
  letI : Nonempty K := ⟨i⟩
  dsimp only
  rw [mixed_action d hL hm (grid_hermitian p) _ l hl,←project_eq,
    ←(project i i).integral_comp_comm (evolved_int d hL hm _ _ (grid_hermitian p))]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    (fun t ht => heat_row d L m ht x hs hp hc hk))

theorem continuum_source (ha : 2≤S.card) (P : Spin →L[ℂ] ℂ) (p : Momentum) :
    Integrable (fun t => ∫ k,unscaled S d L (2*m) x t k) dt ∧
    P (∫ t,(∫ k,unscaled S d L (2*m) x t k) ∂dt)=complete d hL hm P S true (x,p) := by
  obtain ⟨A,hA⟩ := closed_vertex d hL (show 0<2*m by positivity) S ha
  have he : (fun t => ∫ k,unscaled S d L (2*m) x t k) =ᵐ[dt] charged d L (2*m) S x :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => (physical_row S d _ _ x ht).2)
  exact ⟨(hA.2 x).1.congr he.symm,congrArg P (integral_congr_ae he)⟩

end UV.PairPlane.Diagonal

end

/-! Specialize to the same K−1 dimensional ball for the transverse
and paired normal records, and m=1/L. A proper graph is described
only by its labelled incidences, connectivity, valence and unit
polarization components. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)

theorem common_readout (L : ℝ) (q : Momentum) :
    edge T L q=b d L (‖q‖^2) := by
  have he : ‖L • T q‖=‖PairPlane.ray d L (‖q‖^2)‖ := by
    rw [norm_smul,T.norm_map,PairPlane.ray,norm_smul,(axis d).property,mul_one,norm_mul,
      Real.sqrt_sq (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)]
  rw [edge,b,normal_shell_characteristic_radial he]

def halfMass (L : ℝ) := L⁻¹/2
theorem half_pos (hL : 0<L) : 0<halfMass L := by unfold halfMass;positivity
theorem physical_mass (L : ℝ) : 2*halfMass L=L⁻¹ := by unfold halfMass;ring

structure Diagram where
  edges : ℕ
  nodes : ℕ
  src : Fin edges → Option (Fin nodes)
  dst : Fin edges → Option (Fin nodes)
  ext : Bool → Option (Fin nodes)
  route : WilsonIncidenceBasis (groundedNetworkIncidence src dst).row
  proper : ∀ e,connectedAfter src dst e
  valence : ∀ v,2≤(labels (attachLeg src dst ext) v).card
  left : Fin edges → Direction
  right : Fin edges → Direction

def routing (G : Diagram) (e u v : Direction) (r : ℝ) :=
  loads G.ext (beam e u v r) (fun _ => 0)

theorem beam_balance (G : Diagram) (e u v : Direction) (r : ℝ) (z : Chords G.route)
    (w : Option (Fin G.nodes)) :
    incoming G.src G.dst G.ext G.left G.right (beam e u v r)
      (G.route.flow (routing G e u v r) z) w=0 := by
  apply all_balances G.src G.dst G.ext G.route G.left G.right (beam e u v r) (fun _ => 0)
  rw [Finset.sum_const_zero,Fintype.sum_bool,(beam_momenta e u v r).1,
    (beam_momenta e u v r).2.1,neg_add_cancel]

theorem routing_cont (G : Diagram) (e u v : Direction) : Continuous (routing G e u v) := by
  apply continuous_pi
  intro j
  unfold routing loads imbalance
  refine continuous_const.sub (continuous_finset_sum _ (fun i _ => ?_))
  by_cases h : G.ext i=some j
  · simp only [if_pos h]
    change Continuous (fun r : ℝ => r • (if i then opposite e else e).val)
    exact continuous_id.smul continuous_const
  · simp only [if_neg h]
    exact continuous_const

def contribution (G : Diagram) (e u v : Direction) (r : ℝ) :=
  ∫ z, physical T G.route G.left G.right d hL (half_pos hL) (fun _ => trace)
    (attachLeg G.src G.dst G.ext) (fun _ => true) maxwell (beam e u v r)
    (fun _ => 0) (routing G e u v r) z ∂freeMeasure G.route

theorem proper_coefficient (G : Diagram) (e u v : Direction) :
    Quadratic (contribution T hL G e u v) :=
  proper_graphs T G.route G.left G.right d hL (half_pos hL) (fun _ => trace)
    (attachLeg G.src G.dst G.ext) G.valence e u v (fun _ => 0)
    (no_bridges _ _ G.proper) (routing_cont G e u v)

end UV.PairPlane.Diagonal

end

/-! For any finite contractions at each positive order, form the
three-by-three transverse response along one fixed unit direction.
Its inverse after dividing out the tree Maxwell square has a finite
residue in each coefficient, and the tree residue is one. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {d : ℕ} (T : Momentum →ₗᵢ[ℝ] Y d) {L : ℝ} (hL : 0<L)
    (e : Direction) (axes : Fin 3 → Direction) (N : ℕ → ℕ)
    (G : ∀ n,Fin (N n) → Diagram) (c : ∀ n,Fin 3 → Fin 3 → Fin (N n) → ℂ)

def sumGraphs (n : ℕ) (i j : Fin 3) (r : ℝ) :=
  ∑ l,c n i j l * contribution T hL (G n l) e (axes i) (axes j) r

theorem photon_pole :
    ∃ J : ℕ → Transverse,
      (∀ n i j r,sumGraphs T hL e axes N G c n i j r=(r:ℂ)^2*(J n i j).val r) ∧
      treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      (∀ i,(diagonalResidue J 0 i i).val 0=1) ∧
      ∀ n i j,Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r)
        (𝓝[>] 0) (𝓝 ((diagonalResidue J n i j).val 0)) := by
  refine massless _ (fun n i j => ?_)
  exact quadratic_sum (c n i j) (f:=fun l => contribution T hL (G n l) e (axes i) (axes j))
    (fun l => proper_coefficient T hL (G n l) e (axes i) (axes j))

end UV.PairPlane.Diagonal

end

/-! At an arbitrary diagonal root x, the transfer q is the column
increment, so the incoming plane character has exponent −i⟨q,y⟩.
After removing its constant the Fourier walk acts by the difference
of the original character and the character at the root. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [DecidableEq ι]

def character (q y : Momentum) : ℂ := Complex.exp (-Complex.I*(⟪q,y⟫:ℂ))

theorem source_phase (q x y : Momentum) :
    character q (x+y)-character q x=character q x*(character q y-1) := by
  rw [character,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]
  unfold character
  ring

theorem marked_action (S : Finset ι) (q : ι → Momentum) {i : ι} (hi : i∈S)
    (x y k : Momentum) (U : Spin) :
    character (q i) x • walk S q i (fun p => character p y • U) k =
      ((character (q i) (x+y)-character (q i) x)*character k y) • U := by
  have he : character (k+q i) y=character k y*character (q i) y := by
    rw [character,inner_add_left,Complex.ofReal_add,mul_add,Complex.exp_add]
    rfl
  rw [walk,if_pos hi,he,←sub_smul,smul_smul,source_phase]
  congr 1
  ring

variable (S : Finset ι) (x : Data ι) (t : ℝ)

def rootedBoundary (s : Bool) (w : ℝ) := multiplier s w •
  ∫ k,jet (w,s) (pol x) (dressed x t) S packet S k

theorem rim_at_root (s : Bool) :
    Integrable (fun k => ∫ w,lineTerm .closed (pol x) (dressed x t) S k s w) ∧
      (∫ k,∫ w,lineTerm .closed (pol x) (dressed x t) S k s w) =
        ∫ w,rootedBoundary S x t s w := by
  let u := fun (_ : ℝ) => pol x
  let q := fun (_ : ℝ) => dressed x t
  have hn (i) : ‖pol x i‖≤1 := (x.1 i).property.le
  have hi : Integrable (bareSide u q S s 0) (volume.prod volume) :=
    fiber_int (bare_uniform (u:=u) (q:=q) s S (fun _ => continuous_const)
      (fun _ => hn) (fun _ => continuous_const)) 0
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ k,∫ w,bareSide u q S s 0 (w,k))=_
  rw [←integral_prod_symm _ hi,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change (∫ k,multiplier s w • jet (w,s) (pol x) (dressed x t) ∅ packet S k)=_
  rw [integral_smul,gauge_at_root hn]
  rfl

theorem diagonal_replacement (z : Momentum) :
    (∏ i∈S,character (transfers x i) z) • (∫ k,chargeRow S x t k)=
      (∏ i∈S,character (transfers x i) z) • denomC⁻¹ •
        ((∫ w,rootedBoundary S x t false w)-(∫ w,rootedBoundary S x t true w)) := by
  unfold chargeRow rowValue
  rw [integral_smul,integral_sub (rim_at_root S x t false).1 (rim_at_root S x t true).1,
    (rim_at_root S x t false).2,(rim_at_root S x t true).2]

end UV.PairPlane.Diagonal

end

/-! Fixed-time estimate in the rooted resolvent representation,
including the shell factor at every leg. The spectral line and
charged circulation are integrated absolutely before proper time. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Momentum →ₗᵢ[ℝ] Y d) (L m : ℝ) (S : Finset ι)

def weightedMark (x : Data ι) (i : ι) :=
  shell T L (transfers x i)*(lengthAt x i:ℂ)

def heatScale (m t : ℝ) (n : ℕ) := Real.exp (-(m^2)*t)*t^(n-2)

def unweightedRow (x : Data ι) (t : ℝ) :=
  (∏ i∈S,shell T L (transfers x i)) •
    (Real.exp (-(m^2)*t)*(Real.sqrt t)^S.card/t^2) • (∫ k,chargeRow S x t k)

def scaledMarks (x : Data ι) (t : ℝ) :=
  (heatScale m t S.card:ℂ)*∏ i∈S,weightedMark T L x i

omit [Fintype ι] [DecidableEq ι] in
theorem scale_mark_norm (x : Data ι) {t : ℝ} (ht : 0<t) :
    ‖scaledMarks T L m S x t‖=
      heatScale m t S.card * ∏ i∈S,‖transfers x i‖*‖shell T L (transfers x i)‖ := by
  rw [scaledMarks,norm_mul,norm_prod,Complex.norm_real,Real.norm_of_nonneg
    (by unfold heatScale;positivity)]
  simp only [weightedMark,norm_mul,Complex.norm_real,transfer_length,Real.norm_eq_abs,mul_comm]

theorem rooted_estimate (hS : 2≤S.card) :
    ∃ A : Data ι × ℝ → ℝ × Momentum → Spin,Uniform circulation A ∧ ∃ C : ℝ,
      0≤C ∧ ∀ (x : Data ι) (t : ℝ),0<t →
      unweightedRow T L m S x t =
        (∫ p,scaledMarks T L m S x t • A (x,t) p ∂circulation) ∧
      (∫ p,‖scaledMarks T L m S x t • A (x,t) p‖ ∂circulation)≤
        C*(heatScale m t S.card * ∏ i∈S,‖transfers x i‖*‖shell T L (transfers x i)‖) := by
  obtain ⟨A,hA,h⟩ := closed_rows S
  obtain ⟨C,hc,hb⟩ := hA.2.1
  refine ⟨A,hA,C,hc,fun x t ht => ⟨?_,?_⟩⟩
  · have he : Real.exp (-(m^2)*t)*(Real.sqrt t)^S.card/t^2 *
        ((Real.sqrt t)^S.card*∏ i∈S,lengthAt x i)=
        heatScale m t S.card * ∏ i∈S,lengthAt x i := by
      rw [heatScale,pow_sub₀ _ ht.ne' hS,←mul_assoc,div_mul_eq_mul_div,
        mul_assoc _ ((Real.sqrt t)^S.card),←mul_pow,Real.mul_self_sqrt ht.le,mul_div_assoc,div_eq_mul_inv]
    rw [unweightedRow,(h x t).2,smul_smul,he,←real_spin,smul_smul,integral_smul,
      scaledMarks,Complex.ofReal_mul]
    simp only [weightedMark,Finset.prod_mul_distrib,Complex.ofReal_prod]
    congr 1
    ring
  simp only [norm_smul,integral_const_mul]
  rw [←scale_mark_norm T L m S x ht,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _).2 (norm_nonneg _)

end UV.PairPlane.Diagonal

end

