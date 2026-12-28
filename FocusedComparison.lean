import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import UV.CliffordWard
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Mul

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
    simp only [denom,param,rim,point]
    fun_prop
  have hn : Continuous (fun a : ℝ × Momentum => numerator (a.1,s) a.2) := by
    simp only [numerator,param,rim,point]
    exact Continuous.add (by fun_prop) (slash_cont.comp continuous_snd)
  exact (hd.inv₀ (fun _ => denom_ne _ _)).smul hn

theorem kernel_at (z : Line) : Continuous (kernel z) :=
  (kernel_cont z.2).comp (show Continuous (fun k : Momentum => (z.1,k)) by fun_prop)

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
  change _ = diagMap h (f-g)
  rw [diagMap,diagMap,diagMap,diagonal_sub,mul_sub,sub_mul]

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
    simp only [blockGap,param,rim,point]
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have hu : IsUnit (blockGap (x,s) B) := ⟨gapUnit h (x,s),rfl⟩
  simp only [blockR,Matrix.nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse (𝕜:=ℝ) hu).continuousAt.comp x hf.continuousAt

end UV.PairPlane.Diagonal

end

