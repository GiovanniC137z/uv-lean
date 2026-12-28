import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing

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
  have h₂ := (hasDerivAt_exp_smul_const' b (1-s)).comp s
    ((hasDerivAt_id' s).const_sub 1)
  convert h₁.fun_mul h₂ using 1
  simp only [along,evolve,Function.comp_apply,neg_smul,one_smul]
  noncomm_ring

theorem difference (a b : A) : insertion a b (a-b)=evolve a-evolve b := by
  rw [insertion,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => split_derivative a b s) ((along_cont a b _).intervalIntegrable ..)]
  simp [evolve]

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

