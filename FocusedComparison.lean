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
  exact (differentiableAt_inverse (𝕜:=ℝ) hu).continuousAt.comp (hf.continuousAt (x:=x))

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
      · exact continuous_const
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

theorem response_singleton (B : Mat J) (V : ι → Mat J) (z : Line) :
    response z B V [false] ∅ = blockR z B := by
  rw [response_cons]
  simp [response,chooseLine]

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
    rw [sq,mul_assoc,Finset.mul_sum]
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

