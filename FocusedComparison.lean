import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import UV.ContinueFiveBallPortalHeat

/-! Noncommutative heat differentiation, proved first for any
complete normed real algebra. The time interpolation is an actual
operator identity before the trace is taken. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def evolve (a : A) := NormedSpace.exp ℝ a
def along (a b v : A) (s : ℝ) :=
  evolve (s • a)*v*evolve ((1-s) • b)
def insertion (a b v : A) := ∫ s in (0:ℝ)..1,along a b v s

theorem evolve_cont : Continuous (evolve (A:=A)) :=
  NormedSpace.exp_continuous

theorem along_cont (a b v : A) : Continuous (along a b v) := by
  unfold along evolve
  fun_prop

theorem insertion_cont : Continuous (fun p : A×A×A => insertion p.1 p.2.1 p.2.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun p : A×A×A => along p.1 p.2.1 p.2.2)
  unfold Function.uncurry along evolve
  fun_prop

theorem split_derivative (a b : A) (s : ℝ) :
    HasDerivAt (fun t : ℝ => evolve (t • a)*evolve ((1-t) • b)) (along a b (a-b) s) s := by
  have h₁ := hasDerivAt_exp_smul_const a s
  have h₂ := (hasDerivAt_exp_smul_const' b (1-s)).scomp s
    ((hasDerivAt_id' s).const_sub 1)
  convert h₁.fun_mul h₂ using 1
  simp only [along,evolve,Function.comp_apply,neg_smul,one_smul]
  noncomm_ring

theorem difference (a b : A) : insertion a b (a-b)=evolve a-evolve b := by
  rw [insertion,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => split_derivative a b s) ((along_cont a b _).intervalIntegrable ..)]
  simp [evolve]

omit [CompleteSpace A] in
theorem insertion_smul (a b v : A) (t : ℝ) :
    insertion a b (t • v)=t • insertion a b v := by
  simp only [insertion,along,mul_smul_comm,smul_mul_assoc,intervalIntegral.integral_smul]

theorem evolve_derivative {f : ℝ → A} {x : ℝ} {v : A} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => evolve (f y)) (insertion (f x) (f x) v) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={x}ᶜ))
  have ht : Tendsto (fun y => (f y,f x,slope f x y)) (𝓝[≠] x) (𝓝 (f x,f x,v)) :=
    hf.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp h))
  refine ((insertion_cont.tendsto _).comp ht).congr' ?_
  apply Eventually.of_forall
  intro y
  simp only [Function.comp_apply,slope_def_module,insertion_smul,difference]

end UV.ParityFinish

end

/-! Cyclicity removes the first heat position. The mixed derivative
still contains the direct quadratic contact and one integrated
ordered pair of first variations. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a))

theorem same_flow (a : A) (s : ℝ) : evolve ((1-s) • a)*evolve (s • a)=evolve a := by
  unfold evolve
  have hc : Commute ((1-s) • a) (s • a) := ((Commute.refl a).smul_left _).smul_right _
  rw [←NormedSpace.exp_add_of_commute hc,←add_smul,sub_add_cancel,one_smul]

include ht in
theorem trace_variation (a v : A) : τ (insertion a a v)=τ (v*evolve a) := by
  rw [insertion,←τ.intervalIntegral_comp_comm ((along_cont a a v).intervalIntegrable ..)]
  have he (s : ℝ) : τ (along a a v s)=τ (v*evolve a) := by
    rw [along,mul_assoc,ht, mul_assoc,same_flow]
  simp_rw [he]
  simp

include ht in
theorem traced_first {f : ℝ → A} {v : A} {x : ℝ} (h : HasDerivAt f v x) :
    HasDerivAt (fun y => τ (evolve (f y))) (τ (v*evolve (f x))) x := by
  rw [←trace_variation τ ht]
  exact τ.hasFDerivAt.comp_hasDerivAt x (evolve_derivative h)

def thermal (f : ℝ → ℝ → A) (x : ℝ) := deriv (fun y => τ (evolve (f x y))) 0

include ht in
theorem traced_second {f : ℝ → ℝ → A} {v : ℝ → A} {u c : A}
    (hy : ∀ x,HasDerivAt (f x) (v x) 0) (hx : HasDerivAt (fun x => f x 0) u 0)
    (hc : HasDerivAt v c 0) :
    HasDerivAt (thermal τ f)
      (τ (c*evolve (f 0 0)+v 0*insertion (f 0 0) (f 0 0) u)) 0 := by
  have he : thermal τ f=fun x => τ (v x*evolve (f x 0)) :=
    funext fun x => (traced_first τ ht (hy x)).deriv
  rw [he]
  exact τ.hasFDerivAt.comp_hasDerivAt 0 (hc.fun_mul (evolve_derivative hx))

end UV.ParityFinish

end

/-! Second mixed derivative of the heat trace of a square.
The independent Fourier modes are varied before setting the
background to zero. Both orders in the direct term are forced by
the square itself. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a))
  (D U V : A) (t : ℝ)
def cross (a b : A) := b*a+a*b
def source (x y : ℝ) := (-t) • ((D+x • U+y • V)*(D+x • U+y • V))
def response := deriv (thermal τ (source D U V t)) 0

omit [CompleteSpace A] in
theorem shift_derivative (x : ℝ) : HasDerivAt (fun y : ℝ => D+y • U) U x := by
  simpa using (((hasDerivAt_id' x).smul_const U).const_add D)

omit [CompleteSpace A] in
theorem square_right (x : ℝ) :
    HasDerivAt (source D U V t x) ((-t) • cross (D+x • U) V) 0 := by
  change HasDerivAt (fun y => source D U V t x y) _ _
  have h := shift_derivative (D+x • U) V 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

omit [CompleteSpace A] in
theorem square_left :
    HasDerivAt (fun x => source D U V t x 0) ((-t) • cross D U) 0 := by
  have h := shift_derivative D U 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

omit [CompleteSpace A] in
theorem direct_deriv :
    HasDerivAt (fun x : ℝ => (-t) • cross (D+x • U) V) ((-t) • cross U V) 0 := by
  have h := shift_derivative D U 0
  exact ((h.const_mul V).add (h.mul_const V)).const_smul (-t)

include ht in
theorem response_exact :
    let a := (-t) • (D*D)
    response τ D U V t= -t*τ (cross U V*evolve a)+
      t^2*τ (cross D V*insertion a a (cross D U)) := by
  intro a
  unfold response
  rw [(traced_second τ ht (square_right D U V t) (square_left D U V t)
    (direct_deriv D U V t)).deriv]
  simp only [source,zero_smul,add_zero,insertion_smul,smul_mul_assoc,mul_smul_comm,
    map_add,map_smul,smul_eq_mul,a]
  ring

def left_trace (u : A) : A →L[ℝ] ℝ :=
  τ.comp (ContinuousLinearMap.mul ℝ A u)

theorem response_integrand (a u v : A) :
    τ (u*insertion a a v)=∫ s in (0:ℝ)..1, τ (u*along a a v s) := by
  exact ((left_trace τ u).intervalIntegral_comp_comm
    ((along_cont a a v).intervalIntegrable ..)).symm

end UV.ParityFinish

end

/-! Finite Fourier sections with four spin components at each
momentum. No commutation of spin matrices is used to cycle a trace. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator
abbrev Fiber := Matrix (Fin 4) (Fin 4) ℂ
abbrev Modes (K : Type) := Matrix K K Fiber
variable {K : Type} [Fintype K]

def scalarTrace : Fiber →L[ℝ] ℝ where
  toFun B := B.trace.re
  map_add' B C := by simp
  map_smul' r B := by simp
  cont := by simp only [Matrix.trace,Matrix.diag_apply];fun_prop

def spinTrace : Modes K →L[ℝ] ℝ where
  toFun B := ∑ i,scalarTrace (B i i)
  map_add' B C := by simp [Finset.sum_add_distrib]
  map_smul' r B := by simp [Finset.mul_sum]
  cont := by fun_prop

theorem spin_cyclic (B C : Modes K) : spinTrace (B*C)=spinTrace (C*B) := by
  change (∑ i,scalarTrace ((B*C) i i))=(∑ j,scalarTrace ((C*B) j j))
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg Complex.re (Matrix.trace_mul_comm (B i j) (C j i))

theorem evolve_scalar (r : ℝ) : evolve (r • (1 : Fiber))=Real.exp r • (1 : Fiber) := by
  simp only [evolve,←Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.algebraMap_exp_comm (𝕂:=ℝ) (𝔸:=Fiber) r).symm

variable [DecidableEq K]
def thermalDiag (w : K → ℝ) : Modes K := diagonal (fun i => w i • (1:Fiber))

theorem diagonal_flow (w : K → ℝ) (s : ℝ) :
    evolve (s • thermalDiag w)=thermalDiag (fun i => Real.exp (s*w i)) := by
  rw [thermalDiag,evolve,←diagonal_smul,Matrix.exp_diagonal,thermalDiag]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_smul]
  exact evolve_scalar _

theorem diagonal_right (B : Modes K) (w : K → ℝ) (i j : K) :
    (B*thermalDiag w) i j=w j • B i j := by
  rw [thermalDiag,Matrix.mul_diagonal,mul_smul_comm,mul_one]

theorem diagonal_left (w : K → ℝ) (B : Modes K) (i j : K) :
    (thermalDiag w*B) i j=w i • B i j := by
  rw [thermalDiag,Matrix.diagonal_mul,smul_mul_assoc,one_mul]

end UV.ParityFinish

end

/-! Contributions of each ordered momentum pair to the direct term
and the two separated marks in the differentiated Dirac heat trace. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator
variable {K : Type} [Fintype K] [DecidableEq K]

theorem traced_diag (U V : Modes K) (w : K → ℝ) :
    spinTrace (V*U*thermalDiag w)=∑ i,∑ j,w i*scalarTrace (V i j*U j i) := by
  change (∑ i,scalarTrace ((V*U*thermalDiag w) i i))=_
  simp only [diagonal_right,map_smul]
  simp only [Matrix.mul_apply,map_sum,smul_eq_mul,Finset.mul_sum]

theorem contact_pair (U V : Modes K) (w : K → ℝ) :
    spinTrace (cross U V*thermalDiag w)=
      ∑ i,∑ j,(w i+w j)*scalarTrace (V i j*U j i) := by
  rw [cross,add_mul,map_add,traced_diag,traced_diag,Finset.sum_comm (f:=fun i j =>
    w i*scalarTrace (U i j * V j i))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul]
  have he : scalarTrace (U j i*V i j)=scalarTrace (V i j*U j i) :=
    congrArg Complex.re (Matrix.trace_mul_comm _ _)
  rw [he]

theorem ordered_pair (U V : Modes K) (w : K → ℝ) (s : ℝ) :
    spinTrace (V*along (thermalDiag w) (thermalDiag w) U s)=
      ∑ i,∑ j,Real.exp ((1-s)*w i+s*w j)*scalarTrace (V i j*U j i) := by
  rw [along,diagonal_flow,diagonal_flow,←Matrix.mul_assoc,traced_diag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_left,mul_smul_comm,map_smul,smul_eq_mul,Real.exp_add,mul_assoc]

end UV.ParityFinish

end

/-! The signed momenta are k and k+Q on the selected Euclidean
sector plane. The return and outward vertices have opposite spin
commutators. Their product has no residual spin-orbit cross term. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane

variable (Q k : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0)

theorem unit_square : diracSlash u.val*diracSlash u.val=1 := by
  simpa only [u.property,one_pow,Complex.ofReal_one,one_smul] using diracSlash_sq u.val

def elementary (k l : ScalarMomentum) (u : UnitVector ScalarMomentum) :=
  diracSlash k*diracSlash u.val+diracSlash u.val*diracSlash l

theorem return_vertex :
    elementary k (k+Q) u=
      ((2*⟪u.val,k⟫:ℝ):ℂ) • (1:DiracMatrix)+diracSlash u.val*diracSlash Q := by
  rw [elementary,diracSlash_add,mul_add,←add_assoc,add_comm (diracSlash k*diracSlash u.val),
    wilson_slash_anticommutator]

include hQ in
theorem out_vertex :
    elementary (k+Q) k u=
      ((2*⟪u.val,k⟫:ℝ):ℂ) • (1:DiracMatrix)-diracSlash u.val*diracSlash Q := by
  have he := wilson_slash_anticommutator u.val Q
  rw [hQ,mul_zero,Complex.ofReal_zero,zero_smul] at he
  rw [elementary,diracSlash_add,add_mul,eq_neg_of_add_eq_zero_right he,
    ←wilson_slash_anticommutator]
  abel

include hQ in
theorem spin_product :
    elementary k (k+Q) u*elementary (k+Q) k u=
      (((2*⟪u.val,k⟫)^2+‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix) := by
  have he := wilson_slash_anticommutator u.val Q
  rw [hQ,mul_zero,Complex.ofReal_zero,zero_smul] at he
  have hs : (diracSlash u.val*diracSlash Q)*(diracSlash u.val*diracSlash Q)=
      -((‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix) := by
    rw [←mul_assoc,mul_assoc (diracSlash u.val) (diracSlash Q) (diracSlash u.val),
      eq_neg_of_add_eq_zero_right he,mul_neg,←mul_assoc,unit_square,one_mul,neg_mul,diracSlash_sq,
      neg_smul]
  rw [return_vertex,out_vertex Q k u hQ,add_mul,mul_sub,mul_sub,hs,smul_mul_smul,
    one_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  simp only [Complex.ofReal_add,Complex.ofReal_pow,←pow_two,add_smul,neg_smul]
  abel

include hQ in
theorem spin_scalar :
    scalarTrace (elementary k (k+Q) u*elementary (k+Q) k u)=
      4*((2*⟪u.val,k⟫)^2+‖Q‖^2) := by
  rw [spin_product Q k u hQ]
  change (Matrix.trace ((((2*⟪u.val,k⟫)^2+‖Q‖^2:ℝ):ℂ) • (1:DiracMatrix))).re=_
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  norm_num
  <;> ring

end UV.ParityFinish

end

/-! Finite sections of the minimally coupled Dirac square in
sector-plane Fourier coordinates. For direction +Q the matrix has
row k+Q and column k. The returning source has the opposite orientation. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane Classical

variable {K : Type} [Fintype K] [DecidableEq K]
  (p : K → ScalarMomentum) (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)

def slashGrid : Modes K := diagonal (fun i => diracSlash (p i))
def plane : Modes K := Matrix.of fun i j => if p i=p j+Q then diracSlash u.val else 0

theorem free_grid (t : ℝ) :
    (-t) • (slashGrid p*slashGrid p)=thermalDiag (fun i => -t*‖p i‖^2) := by
  rw [slashGrid,diagonal_mul_diagonal,←diagonal_smul,thermalDiag]
  congr 1
  funext i
  rw [Pi.smul_apply,diracSlash_sq,MulAction.mul_smul]
  have he : ((‖p i‖^2:ℝ):ℂ) • (1:DiracMatrix)=(‖p i‖^2:ℝ) • (1:DiracMatrix) := by
    ext j k
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  rw [he]

omit [DecidableEq K] [Fintype K] in
theorem plane_front (i j : K) : plane p Q u j i=
    if p j=p i+Q then diracSlash u.val else 0 := rfl

omit [DecidableEq K] [Fintype K] in
theorem plane_back (i j : K) : plane p (-Q) u i j=
    if p j=p i+Q then diracSlash u.val else 0 := by
  have he : p i=p j+ -Q ↔ p j=p i+Q := by
    rw [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  simp only [plane_front,he]

omit [DecidableEq K] [Fintype K] in
theorem contact_value (i j : K) :
    scalarTrace (plane p (-Q) u i j*plane p Q u j i)=if p j=p i+Q then 4 else 0 := by
  rw [plane_back,plane_front]
  split
  · rw [unit_square]
    change (Matrix.trace (1:DiracMatrix)).re=_
    simp
  simp

theorem mixed_entry (V : Modes K) (i j : K) :
    cross (slashGrid p) V i j=V i j*diracSlash (p j)+diracSlash (p i)*V i j := by
  rw [cross,Matrix.add_apply,slashGrid,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem spin_value (hQ : ⟪u.val,Q⟫=0) (i j : K) :
    scalarTrace (cross (slashGrid p) (plane p (-Q) u) i j*
      cross (slashGrid p) (plane p Q u) j i)=
      if p j=p i+Q then 4*((2*⟪u.val,p i⟫)^2+‖Q‖^2) else 0 := by
  rw [mixed_entry,mixed_entry,plane_back,plane_front]
  split
  next he =>
    rw [he,add_comm (diracSlash u.val * _),add_comm (diracSlash u.val * _)]
    exact spin_scalar Q (p i) u hQ
  simp

end UV.ParityFinish

end

/-! Exact pair decomposition of the differentiated finite-section
heat trace. Once k and k+Q are retained, the summand is independent
of every other mode in the section. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane Classical
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum) (t : ℝ)

def seagull (k : ScalarMomentum) :=
  (Real.exp (-t*‖k‖^2)+Real.exp (-t*‖k+Q‖^2))*4
def separated (k : ScalarMomentum) (s : ℝ) :=
  portalHeatLeg t s Q k*(4*((2*⟪u.val,k⟫)^2+‖Q‖^2))
def pairHeat (k : ScalarMomentum) :=
  -t*seagull Q t k+t^2*∫ s in (0:ℝ)..1,separated Q u t k s

variable {K : Type} [Fintype K] [DecidableEq K] (p : K → ScalarMomentum)
local notation "U" => plane p Q u
local notation "V" => plane p (-Q) u
local notation "D" => slashGrid p
local notation "A" => thermalDiag (fun i => -t*‖p i‖^2)

theorem section_contact :
    spinTrace (cross U V*evolve A)=∑ i,∑ j,if p j=p i+Q then seagull Q t (p i) else 0 := by
  have he : evolve A=thermalDiag (fun i => Real.exp (-t*‖p i‖^2)) := by
    simpa only [one_smul,one_mul] using diagonal_flow (fun i => -t*‖p i‖^2) 1
  rw [he,contact_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [contact_value]
  split
  next h => rw [h,seagull]
  rw [mul_zero]

theorem section_ordered (hQ : ⟪u.val,Q⟫=0) (s : ℝ) :
    spinTrace (cross D V*along A A (cross D U) s)=
      ∑ i,∑ j,if p j=p i+Q then separated Q u t (p i) s else 0 := by
  rw [ordered_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [spin_value p Q u hQ]
  split
  next h =>
    rw [h,separated,portalHeatLeg]
    congr 2
    ring
  rw [mul_zero]

theorem section_jet (hQ : ⟪u.val,Q⟫=0) :
    response spinTrace D U V t=
      ∑ i,∑ j,if p j=p i+Q then pairHeat Q u t (p i) else 0 := by
  have hb := response_exact (spinTrace (K:=K)) spin_cyclic D U V t
  dsimp only at hb
  rw [hb,free_grid,section_contact,response_integrand]
  simp_rw [section_ordered Q u t p hQ]
  let f := fun i j s => if p j=p i+Q then separated Q u t (p i) s else 0
  have hc (i j : K) : Continuous (f i j) := by
    unfold f
    split
    · unfold separated portalHeatLeg;fun_prop
    exact continuous_const
  have he : (∫ s in (0:ℝ)..1,∑ i,∑ j,f i j s)=∑ i,∑ j,∫ s in (0:ℝ)..1,f i j s := by
    rw [intervalIntegral.integral_finset_sum (f:=fun i s => ∑ j,f i j s)
      (fun i _ => (continuous_finset_sum _ fun j _ => hc i j).intervalIntegrable ..)]
    exact Finset.sum_congr rfl fun i _ =>
      intervalIntegral.integral_finset_sum (fun j _ => (hc i j).intervalIntegrable ..)
  dsimp only [f] at he
  rw [he]
  simp only [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p j=p i+Q <;> simp [h,pairHeat]

end UV.ParityFinish

end

/-! The spin and orbital integrations use the same transverse unit
vector. The integrand is nonnegative before sewing opposite marks.
After the charged momentum integral, the remaining density is
continuous on the whole closed insertion interval. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0) {t : ℝ} (ht : 0<t)
include ht

theorem contact_trace :
    Integrable (seagull Q t) ∧ (∫ k,seagull Q t k)=8*(Real.pi^2/t^2) := by
  let g := fun k : ScalarMomentum => Real.exp (-t*‖k‖^2)
  have hi : Integrable g := scalar_gaussian_integrable ht
  have hj : Integrable (fun k => g (k+Q)) :=
    (measurePreserving_add_right volume Q).integrable_comp_of_integrable hi
  refine ⟨(hi.add hj).mul_const 4,?_⟩
  change (∫ k,(g k+g (k+Q))*4)=_
  rw [integral_mul_const,integral_add hi hj,integral_add_right_eq_self g]
  dsimp only [g]
  rw [scalar_gaussian_integral ht]
  ring

include hQ

theorem separated_value (s : ℝ) :
    Integrable (fun k => separated Q u t k s) ∧
    (∫ k,separated Q u t k s)=4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*
      Real.exp (-(t*‖Q‖^2)*(s*(1-s))) := by
  have hi : Integrable (portalHeatLeg t s Q) :=
    two_line_gaussian_integrable (by linarith : 0<t*(1-s)+t*s) Q
  have hj : Integrable (fun k => (2*⟪u.val,k⟫)^2*portalHeatLeg t s Q k) := by
    apply Integrable.of_integral_ne_zero
    rw [portal_gaussian_orbital ht _ _ _ hQ,portal_gaussian_spin ht]
    positivity
  have he (k) : separated Q u t k s=4*((2*⟪u.val,k⟫)^2*portalHeatLeg t s Q k+
      ‖Q‖^2*portalHeatLeg t s Q k) := by rw [separated]; ring
  simp_rw [he]
  refine ⟨(hj.add (hi.const_mul (‖Q‖^2))).const_mul 4,?_⟩
  rw [integral_const_mul,integral_add hj (hi.const_mul _),integral_const_mul,
    portal_gaussian_orbital ht _ _ _ hQ,portal_gaussian_spin ht]
  ring

theorem separated_joint :
    Integrable (fun p : ScalarMomentum×ℝ => separated Q u t p.1 p.2)
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have hm : Continuous (fun p : ScalarMomentum×ℝ => separated Q u t p.1 p.2) := by
    unfold separated portalHeatLeg;fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨.of_forall fun s => (separated_value Q u hQ ht s).1,?_⟩
  have hp (k s) : ‖separated Q u t k s‖=separated Q u t k s :=
    Real.norm_of_nonneg (by unfold separated portalHeatLeg;positivity)
  simp_rw [hp,fun s => (separated_value Q u hQ ht s).2]
  exact (show Continuous (fun s : ℝ => 4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*
      Real.exp (-(t*‖Q‖^2)*(s*(1-s)))) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end UV.ParityFinish

end

/-! Cyclic trace, direct contact and integration by parts in the
relative insertion time give the factor of h. The normalization
includes the full Fourier measure and the parity factor one half. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0) {t : ℝ} (ht : 0<t)
include ht hQ

theorem separated_trace :
    Integrable (fun k => ∫ s in (0:ℝ)..1,separated Q u t k s) ∧
    (∫ k,∫ s in (0:ℝ)..1,separated Q u t k s)=
      4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*portalSpinMark (t*‖Q‖^2) := by
  have he := separated_joint Q u hQ ht
  simp only [intervalIntegral.integral_of_le zero_le_one,portalSpinMark]
  refine ⟨he.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=separated Q u t) he]
  simp_rw [fun s => (separated_value Q u hQ ht s).2,integral_const_mul]

theorem pair_trace (hq : Q≠0) :
    Integrable (pairHeat Q u t) ∧
    (∫ k,pairHeat Q u t k)=16*Real.pi^2*‖Q‖^2*portalMark (t*‖Q‖^2) := by
  obtain ⟨hi,he⟩ := separated_trace Q u hQ ht
  obtain ⟨hj,hf⟩ := contact_trace Q ht
  refine ⟨(hj.const_mul (-t)).add (hi.const_mul (t^2)),?_⟩
  unfold pairHeat
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,
    integral_const_mul,he,hf]
  have hX : 0<‖Q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have h := portal_mark_contact (mul_ne_zero ht.ne' hX.ne')
  calc
    _ = 4*Real.pi^2*‖Q‖^2*(portalSpinMark (t*‖Q‖^2)+
      2*(portalSpinMark (t*‖Q‖^2)-1)/(t*‖Q‖^2)) := by
        field_simp
        <;> ring
    _ = _ := by rw [h];ring

def polarizationHeat (t : ℝ) :=
  (∫ k,pairHeat Q u t k)/(2*(2*Real.pi)^4*‖Q‖^2)

theorem polarization_value (hq : Q≠0) :
    polarizationHeat Q u t=portalMark (t*‖Q‖^2)/(2*Real.pi^2) := by
  rw [polarizationHeat,(pair_trace Q u hQ ht hq).2]
  have hx := norm_pos_iff.mpr hq
  field_simp
  <;> ring

end UV.ParityFinish

end

