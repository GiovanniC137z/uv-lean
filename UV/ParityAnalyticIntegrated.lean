import UV.ParityAnalyticWindow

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
