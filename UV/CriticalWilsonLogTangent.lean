import UV.CriticalWilsonLogRatio
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The real Fréchet derivative exists on the ambient Hilbert–Schmidt space near every skew point. The determinant ratio gives its supporting linear form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable [DecidableEq I] {a b : HSKernel I}

theorem Skew.differentiable (h : Skew a) : DifferentiableAt ℝ Q a := by
  have f := ((hs_det_hasFDerivAt a).restrictScalars ℝ).differentiableAt
  have k := (f.norm ℂ h.ne).log (norm_ne_zero_iff.mpr h.ne)
  exact ((differentiableAt_id (𝕜:=ℝ) (x:=a)).norm_sq ℂ).sub (k.const_mul 2)

omit [DecidableEq I] in
theorem Skew.contract (h : Skew a) (b : HSKernel I) :
    ‖times (R a) b‖ ≤ ‖b‖ :=
  (times_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h.unit.2)

def slope (a b : HSKernel I) :=
  2*inner ℝ a b + 2*(tr a (times (R a) b)).re

theorem Skew.tangent (h : Skew a) (p : hsDet (a+b) ≠ 0) :
    Q a + slope a b ≤ Q (a+b) := by
  have d := Q_nn (times (R a) b)
  have r := pow_le_pow_left₀ (norm_nonneg _) (h.contract b) 2
  unfold Q at d ⊢
  rw [h.log_ratio p,norm_add_sq_real]
  unfold slope
  linarith only [d,r]

omit [DecidableEq I] in
theorem slope_smul (a b : HSKernel I) (t : ℝ) : slope a (t • b) = t*slope a b := by
  unfold slope tr
  rw [real_inner_smul_right,ContinuousLinearMap.map_smul_of_tower,
    ← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  ring


end UV.CriticalWilson.LogDeficit
