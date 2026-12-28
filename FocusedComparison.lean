import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import UV.CliffordWard
import Mathlib.Analysis.CStarAlgebra.Matrix
import UV.ContinueNormalPhotonEnvelope
import Mathlib.MeasureTheory.Integral.Prod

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

/-! Absolute estimates before any integrations, together with
continuity after the charged variables have been integrated.
Uniform refers to the full norm integral over all of these variables. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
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
  refine ⟨measurable_const.smul h.1,⟨‖a‖*A,by positivity,fun x => ?_⟩,?_⟩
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
  · exact (hw.smul (h.2.2.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (fa (x,t)).2) (norm_nonneg _)
  · exact continuous_const.smul (h.2.2.comp (continuous_id.prodMk continuous_const))

end UV.PairPlane.Diagonal

end

