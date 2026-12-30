import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-! Current from the transverse source modulo the exact derivative
of its boundary term on one final-state fiber. -/
noncomputable section
namespace UV.TransverseMode
open Complex
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def mode (w : ℝ) (P : H) (t : ℝ) : H :=
  Complex.exp (I*w*t) • P

theorem source (P J : H) (w t : ℝ) (A : ℝ → ℂ) (a : ℂ) (ha : HasDerivAt A a t) :
    (-a) • mode w P t + A t • mode w J t +
      deriv (A • mode w P) t =
    A t • mode w ((I*w) • P + J) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (I*w)).cexp
  have hm : HasDerivAt (mode w P) ((Complex.exp (I*w*t)*(I*w)) • P) t := by
    simpa [mode] using h.smul_const P
  rw [(ha.smul hm).deriv]
  unfold mode
  simp only [smul_add,smul_smul]
  module

end UV.TransverseMode
