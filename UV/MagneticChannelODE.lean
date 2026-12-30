import UV.LateFinishMixed
import Mathlib.Tactic

/-! From the common radial operator with opposite tilts to the Wronskian. -/
noncomputable section
namespace UV.MagneticChannel
open Real MeasureTheory Set

def ρ (u : ℝ) := (1-u^2)*√(1-u^2)

theorem rho_deriv {u : ℝ} (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt ρ (-3*u*√(1-u^2)) u := by
  have hs : 0<1-u^2 := by nlinarith [hu.1,hu.2]
  have h : HasDerivAt (fun z : ℝ => 1-z^2) (-2*u) u := by
    convert ((hasDerivAt_id' u).pow 2).const_sub 1 using 1
    ring
  convert h.mul (h.sqrt hs.ne') using 1
  field_simp
  nlinarith [congrArg (fun x => x*u) (Real.sq_sqrt hs.le)]

def eqn (f V : ℝ → ℝ) (M κ u : ℝ) : Prop :=
  (V u - M*u)*f u=κ*((1-u^2)*deriv (deriv f) u - 3*u*deriv f u)

def W (f g : ℝ → ℝ) (u : ℝ) := ρ u*(deriv f u*g u-f u*deriv g u)

variable {M N κ : ℝ} {f g V : ℝ → ℝ}

theorem wronskian {u : ℝ} (hu : u ∈ Ioo (-1) 1) (hk : 0<κ)
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (hf' : DifferentiableAt ℝ (deriv f) u) (hg' : DifferentiableAt ℝ (deriv g) u)
    (ef : eqn f V M κ u) (eg : eqn g V (-N) κ u) :
    HasDerivAt (W f g) (-(M+N)*u*√(1-u^2)*f u*g u/κ) u := by
  have h := (rho_deriv hu).mul ((hf'.hasDerivAt.mul hg.hasDerivAt).sub
    (hf.hasDerivAt.mul hg'.hasDerivAt))
  convert h using 1
  unfold eqn at ef eg
  rw [div_eq_iff hk.ne']
  simp only [ρ,Pi.sub_apply,Pi.mul_apply]
  linear_combination √(1-u^2)*g u * ef - √(1-u^2)*f u * eg

end UV.MagneticChannel
