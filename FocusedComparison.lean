import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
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

