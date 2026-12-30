import UV.CriticalWilsonLogTangent

/-! The supporting form computes the derivative in every Hilbert–Schmidt direction, including variations without skew symmetry. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


def linear (a : HSKernel I) : HSKernel I →L[ℝ] ℝ :=
  (2:ℝ) • innerSL ℝ a +
    (2:ℝ) • Complex.reCLM.comp (((innerSL ℂ (dagger a)).comp (times (R a))).restrictScalars ℝ)

theorem linear_apply (a b : HSKernel I) : linear a b = slope a b := rfl

variable [DecidableEq I] {a : HSKernel I}

theorem Skew.differential (h : Skew a) : HasFDerivAt Q (linear a) a := by
  have m : IsLocalMin (fun x => Q x - linear a x) a := by
    filter_upwards [(hs_det_continuous.continuousAt (x:=a)).eventually_ne h.ne] with x hx
    have e : a + (x-a) = x := by abel
    have u := h.tangent (b:=x-a) (by rwa [e])
    rw [e,←linear_apply,map_sub] at u
    change Q a - linear a a ≤ Q x - linear a x
    linarith
  have e := m.hasFDerivAt_eq_zero (h.differentiable.hasFDerivAt.sub (linear a).hasFDerivAt)
  rw [← sub_eq_zero.mp e]
  exact h.differentiable.hasFDerivAt

theorem Skew.derivative (h : Skew a) (b : HSKernel I) :
    fderiv ℝ Q a b = slope a b := by
  rw [h.differential.fderiv,linear_apply]


end UV.CriticalWilson.LogDeficit
