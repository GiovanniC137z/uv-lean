import UV.CriticalWilsonLogResolvent

/-! Differentiate the full inverse in operator norm and the correction I − R in Hilbert–Schmidt norm along a differentiable curve. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}


variable {f : ℝ → HSKernel I} {b : HSKernel I} {t : ℝ}

theorem inverse_path (d : HasDerivAt f b t) (h : Skew (f t)) :
    HasDerivAt (fun y => R (f y)) (-(R (f t) * op b * R (f t))) t := by
  have g : HasDerivAt (fun y => 1 + op (f y)) (op b) t :=
    (((op (I:=I)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d).const_add 1
  have u := h.unit.1
  refine ((hasFDerivAt_ringInverse (𝕜:=ℝ) u.unit).comp_hasDerivAt t g).congr_deriv ?_
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply]
  rw [show R (f t) = (↑u.unit⁻¹ : Op I) from Ring.inverse_unit u.unit]

def changeR (a b : HSKernel I) :=
  times (-(R a * op b * R a)) a + times (R a) b

theorem correction_path (d : HasDerivAt f b t) (h : Skew (f t)) :
    HasDerivAt (fun y => correction (f y)) (changeR (f t) b) t := by
  have p := ((times (I:=I)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (inverse_path d h)
  have q := (ContinuousLinearMap.restrictScalarsL ℂ (HSKernel I) (HSKernel I) ℝ ℝ).hasFDerivAt.comp_hasDerivAt t p
  exact q.clm_apply d

theorem changeR_op {a : HSKernel I} (h : Skew a) (b : HSKernel I) :
    op (changeR a b) = R a * op b * R a := by
  have e := h.left
  rw [mul_add,mul_one] at e
  rw [changeR,map_add,times_op,times_op,neg_mul,mul_assoc (R a * op b),
    show R a * op a = 1 - R a from eq_sub_of_add_eq' e,mul_sub,mul_one]
  abel


end UV.CriticalWilson.LogDeficit
