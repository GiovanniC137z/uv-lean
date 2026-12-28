import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Normed.Module.FiniteDimension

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

theorem shift_derivative (x : ℝ) : HasDerivAt (fun y : ℝ => D+y • U) U x := by
  simpa using (((hasDerivAt_id' x).smul_const U).const_add D)

theorem square_right (x : ℝ) :
    HasDerivAt (source D U V t x) ((-t) • cross (D+x • U) V) 0 := by
  have h := shift_derivative (D+x • U) V 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

theorem square_left :
    HasDerivAt (fun x => source D U V t x 0) ((-t) • cross D U) 0 := by
  have h := shift_derivative D U 0
  simpa [source,cross] using (h.fun_mul h).const_smul (-t)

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
  simp only [diagonal_right,map_smul,Matrix.mul_apply,map_sum,smul_eq_mul,Finset.mul_sum]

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

