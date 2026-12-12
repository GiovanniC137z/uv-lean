import UV.RadialWardCubic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Compactified, rescaled longitudinal trace. The divided difference
removes the apparent singularity at zero inverse radius. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

namespace Compact

def out (p : ℝ) (z : ℝ × ℝ) := 1 + 2*z.2*z.1 + (z.1*p)^2
def shift (M p : ℝ) (z : ℝ × ℝ) :=
  (2*z.2 + p^2*z.1) / (sqrt (out p z + (M*z.1)^2) + sqrt (1+(M*z.1)^2))
def back (M p : ℝ) (z : ℝ × ℝ) := shift M p (z.1,-z.2)
def bend (M p : ℝ) (z : ℝ × ℝ) :=
  (2*p^2 - back M p z ^ 2 - shift M p z ^ 2)/(2*sqrt (1+(M*z.1)^2))
def trace (a M m e p : ℝ) (z : ℝ × ℝ) :=
  4*e^2 * (a * bend M p z * dslope exp 0 (a*(back M p z + shift M p z)) *
      exp (-a*shift M p z) -
    z.2 / (1+(m*z.1)^2) * exp (a*back M p z) +
    (z.2+p^2*z.1)/(out p z + (m*z.1)^2) * exp (-a*shift M p z))

theorem smooth_exp (x : ℝ) : ContDiffAt ℝ 1 (dslope exp 0) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := (analyticAt_rexp : AnalyticAt ℝ exp 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have h : ContDiffAt ℝ 1 (fun t : ℝ => (t-0)⁻¹ * (exp t - exp 0)) x := by
      simpa only [sub_zero] using
        ((contDiffAt_id.inv hx).mul (contDiff_exp.contDiffAt.sub contDiffAt_const) :
          ContDiffAt ℝ 1 (fun t : ℝ => t⁻¹ * (exp t - exp 0)) x)
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with t ht
    simp only [dslope_of_ne exp ht,slope,vsub_eq_sub,smul_eq_mul]

theorem smooth_shift (M p : ℝ) (z : ℝ × ℝ) (ho : 0 < out p z) :
    ContDiffAt ℝ 1 (shift M p) z := by
  have h : ContDiffAt ℝ 1 (out p) z := by unfold out; fun_prop
  unfold shift
  refine ContDiffAt.div (by fun_prop) (ContDiffAt.add
    (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity))
    (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity))) (by dsimp; positivity)

theorem smooth (a M m e p : ℝ) (z : ℝ × ℝ) (ho : 0 < out p z)
    (hb : 0 < out p (z.1,-z.2)) :
    ContDiffAt ℝ 1 (trace a M m e p) z := by
  have h : ContDiffAt ℝ 1 (out p) z := by unfold out; fun_prop
  have h₁ := smooth_shift M p z ho
  have h₂ : ContDiffAt ℝ 1 (back M p) z :=
    (smooth_shift M p _ hb).comp z (f := fun y : ℝ × ℝ => (y.1,-y.2)) (by fun_prop)
  have h₃ : ContDiffAt ℝ 1 (bend M p) z := by
    unfold bend
    exact ContDiffAt.div (by fun_prop)
      (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity)))
      (by dsimp; positivity)
  have h₄ : ContDiffAt ℝ 1 (fun y => dslope exp 0 (a*(back M p y + shift M p y))) z :=
    (smooth_exp _).comp z (f := fun y => a*(back M p y + shift M p y)) (by fun_prop)
  unfold trace
  refine ContDiffAt.mul (by fun_prop) (ContDiffAt.add (ContDiffAt.sub
    (ContDiffAt.mul (ContDiffAt.mul (by fun_prop) h₄) (by fun_prop))
    (ContDiffAt.mul (ContDiffAt.div (by fun_prop) (by fun_prop) (by dsimp; positivity))
      (by fun_prop))) (ContDiffAt.mul (ContDiffAt.div (by fun_prop) (by fun_prop)
        (by dsimp; positivity)) (by fun_prop)))

theorem trace_zero (a M m e : ℝ) (P : DiracMomentum) (n : UnitVector DiracMomentum) :
    trace a M m e ‖P‖ (0,⟪n.val,P⟫) = leading a e P n.val := by
  have hs (x : ℝ) : shift M ‖P‖ (0,x) = x := by
    simp [shift,out]
    ring
  simp only [trace,bend,back,hs,neg_add_cancel,mul_zero,dslope_same,Real.deriv_exp,exp_zero,
    out,mul_neg,neg_mul,leading]
  ring_nf

end Compact
end UV.SectorPlane.RadialWard
