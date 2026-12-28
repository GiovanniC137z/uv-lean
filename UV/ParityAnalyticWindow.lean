import UV.ParityAnalyticCompact
import UV.ParityAnalyticHessian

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
    ((h.const_mul V).add (h.mul_const V)).const_smul (-t)
  simp only [firstTrace,zero_smul,add_zero]
  exact τ.hasFDerivAt.comp_hasDerivAt x (hc.fun_mul (evolve_derivative hu))

end UV.ParityFinish
