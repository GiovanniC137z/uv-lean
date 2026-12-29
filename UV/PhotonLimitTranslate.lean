import Mathlib.Analysis.Distribution.SchwartzSpace

/-! Pullback by translation on real Schwartz space, including commutation of each directional derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Tempered
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem growth (h:E):Function.HasTemperateGrowth (fun x:E=>-h+x):=by
  apply Function.HasTemperateGrowth.of_fderiv _ (by fun_prop) (k:=1) (C:=1+‖h‖)
  · intro x
    rw [pow_one]
    have t:=norm_add_le (-h) x
    rw [norm_neg] at t
    nlinarith [mul_nonneg (norm_nonneg h) (norm_nonneg x)]
  have t:fderiv ℝ (fun x:E=>-h+x)=fun _=>ContinuousLinearMap.id ℝ E:=by
    funext x
    exact ((hasFDerivAt_id x).const_add (-h)).fderiv
  rw [t]
  exact Function.HasTemperateGrowth.const _

def shift (h:E):SchwartzMap E ℝ→L[ℝ] SchwartzMap E ℝ:=
  SchwartzMap.compCLMOfAntilipschitz ℝ (growth h) (isometry_add_left (-h)).antilipschitz

theorem shift_read (f:SchwartzMap E ℝ) (h x:E):shift h f (h+x)=f x:=by
  change f (-h+(h+x))=f x
  rw [neg_add_cancel_left]

theorem shift_d (f:SchwartzMap E ℝ) (h v:E):
    SchwartzMap.pderivCLM ℝ v (shift h f)=shift h (SchwartzMap.pderivCLM ℝ v f):=by
  ext x
  have s:=((f.hasFDerivAt (-h+x)).comp x ((hasFDerivAt_id x).const_add (-h))).fderiv
  change fderiv ℝ (⇑f ∘ fun y=>-h+y) x v=fderiv ℝ f (-h+x) v
  rw [s]
  rfl

end Tempered
end UV.PhotonLimit
