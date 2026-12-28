import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Calculus.ParametricIntegral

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

/-! Differentiation on compact heat windows with a merely integrable
signed weight. The simultaneous bound comes from continuity on a
rectangle and is independent of the source in a neighborhood. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {l r : ℝ} {w : ℝ → ℝ} (hw : IntegrableOn w (Icc l r))

def window (w : ℝ → ℝ) (l r : ℝ) (g : ℝ → ℝ) := ∫ t in Icc l r,w t*g t

include hw

theorem window_int {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t => w t*g t) (Icc l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_bound_of_continuousOn hg.continuousOn
  apply (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

theorem window_derivative {g h : ℝ → ℝ → ℝ}
    (hc : ∀ x,Continuous (g x)) (hd : Continuous (Function.uncurry h))
    (hv : ∀ x t,HasDerivAt (fun y => g y t) (h x t) x) :
    HasDerivAt (fun x => window w l r (g x)) (window w l r (h 0)) 0 := by
  have hk := (isCompact_closedBall (0:ℝ) 1).prod (isCompact_Icc (a:=l) (b:=r))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  have he : Continuous (h 0) := hd.comp (f:=fun t => ((0:ℝ),t)) (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Icc l r))
    (F:=fun x t => w t*g x t) (F':=fun x t => w t*h x t)
    (bound:=fun t => ‖w t‖*C) (show (0:ℝ)<1 from zero_lt_one)
    (.of_forall fun x => (window_int hw (hc x)).aestronglyMeasurable)
    (window_int hw (hc 0)) (window_int hw he).aestronglyMeasurable ?_
    (hw.norm.mul_const C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hC (x,t) ⟨Metric.ball_subset_closedBall hx,ht⟩) (norm_nonneg _)
  exact .of_forall fun t x _ => (hv x t).const_mul (w t)

end UV.ParityFinish

end

/-! Ordinary mixed derivatives of integrated matrix heat traces.
The reference operator can be any fixed matrix. It drops out in
both source derivatives. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a)) (D U V : A)

def heatTrace (x y t : ℝ) := τ (evolve (source D U V t x y))

def firstTrace (x y t : ℝ) :=
  τ (((-t) • cross (D+x • U+y • V) V)*evolve (source D U V t x y))

def mixedTrace (x t : ℝ) :=
  let a := source D U V t x 0
  τ (((-t) • cross U V)*evolve a+
    ((-t) • cross (D+x • U) V)*insertion a a ((-t) • cross (D+x • U) U))

theorem trace_time (x y : ℝ) : Continuous (heatTrace τ D U V x y) := by
  unfold heatTrace source evolve;fun_prop

theorem first_cont (x : ℝ) : Continuous (Function.uncurry (firstTrace τ D U V x)) := by
  unfold Function.uncurry firstTrace source cross evolve;fun_prop

theorem both_cont : Continuous (Function.uncurry (mixedTrace τ D U V)) := by
  have he : Continuous (fun p : ℝ×ℝ => source D U V p.2 p.1 0) := by unfold source;fun_prop
  have hi : Continuous (fun p : ℝ×ℝ => insertion (source D U V p.2 p.1 0)
      (source D U V p.2 p.1 0) ((-p.2) • cross (D+p.1 • U) U)) :=
    insertion_cont.comp (he.prodMk (he.prodMk
      (show Continuous (fun p : ℝ×ℝ => (-p.2) • cross (D+p.1 • U) U) by unfold cross;fun_prop)))
  unfold Function.uncurry mixedTrace
  dsimp only
  exact τ.continuous.comp ((continuous_snd.neg.smul continuous_const |>.mul
    (evolve_cont.comp he)).add ((show Continuous (fun p : ℝ×ℝ =>
      (-p.2) • cross (D+p.1 • U) V) by unfold cross;fun_prop).mul hi))

include ht in
theorem trace_slope (x y t : ℝ) :
    HasDerivAt (fun b => heatTrace τ D U V x b t) (firstTrace τ D U V x y t) y := by
  have h := shift_derivative (D+x • U) V y
  exact traced_first τ ht (f:=source D U V t x) ((h.fun_mul h).const_smul (-t))

theorem mixed_slope (x t : ℝ) :
    HasDerivAt (fun a => firstTrace τ D U V a 0 t) (mixedTrace τ D U V x t) x := by
  have h := shift_derivative D U x
  have hu : HasDerivAt (fun a => source D U V t a 0)
      ((-t) • cross (D+x • U) U) x := by
    simpa [source,cross] using (h.fun_mul h).const_smul (-t)
  have hc : HasDerivAt (fun a : ℝ => (-t) • cross (D+a • U) V) ((-t) • cross U V) x :=
    ((h.const_mul V).add (h.mul_const V)).const_smul _
  simp only [firstTrace,zero_smul,add_zero]
  exact τ.hasFDerivAt.comp_hasDerivAt x (hc.fun_mul (evolve_derivative hu))

end UV.ParityFinish

end

/-! The regulator is placed only on the heat window. There is no
cutoff in spatial or geometric-time momentum on the limiting
Fourier coefficient. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (τ : A →L[ℝ] ℝ) (ht : ∀ a b,τ (a*b)=τ (b*a)) (D U V : A)
  {w : ℝ → ℝ} {l r : ℝ} (hw : IntegrableOn w (Icc l r))

def generating (w : ℝ → ℝ) (l r x y : ℝ) :=
  window w l r (heatTrace τ D U V x y)-window w l r (heatTrace τ D U V 0 0)

def jet (F : ℝ → ℝ → ℝ) := deriv (fun x => deriv (F x) 0) 0

include ht hw

theorem generated_first (x : ℝ) :
    HasDerivAt (generating τ D U V w l r x)
      (window w l r (firstTrace τ D U V x 0)) 0 :=
  (window_derivative hw (trace_time τ D U V x) (first_cont τ D U V x)
    (trace_slope τ ht D U V x)).sub_const _

theorem window_hessian :
    jet (generating τ D U V w l r)=window w l r (response τ D U V) := by
  have hf (x : ℝ) : Continuous (firstTrace τ D U V x 0) :=
    (first_cont τ D U V x).comp (f:=fun t => ((0:ℝ),t)) (continuous_const.prodMk continuous_id)
  have h := window_derivative hw (g:=fun x => firstTrace τ D U V x 0) hf (both_cont τ D U V) (mixed_slope τ D U V)
  have he (t : ℝ) : mixedTrace τ D U V 0 t=response τ D U V t := by
    rw [response,(traced_second τ ht (square_right D U V t) (square_left D U V t)
      (direct_deriv D U V t)).deriv]
    simp only [mixedTrace,zero_smul,add_zero]
  rw [jet,show (fun x => deriv (generating τ D U V w l r x) 0)=
      (fun x => window w l r (firstTrace τ D U V x 0)) from
        funext fun x => (generated_first τ ht D U V hw x).deriv,
    h.deriv,show mixedTrace τ D U V 0=response τ D U V from funext he]

end UV.ParityFinish

end

