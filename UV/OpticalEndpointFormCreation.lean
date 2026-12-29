import UV.OpticalEndpointFormReader

/-! The exact CAR for each finite smeared hole creator gives a row estimate independent of the number of hole modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K] [DecidableEq Γ]

open ContinuousLinearMap

theorem mixed_cre [DecidableEq I] {h:I→K} (ih:Function.Injective h):
    MixedCAR (fun i=>creator (Γ:=Unit) (h i)):=by
  intro i j
  have a:=occupation_mixed (Γ:=Unit) (h j) (h i)
  simp only [star_eq_adjoint,occupation_adjoint,ih.eq_iff] at a
  change star (creator (Γ:=Unit) (h i))*creator (h j)+creator (h j)*star (creator (h i))=_
  rw [star_eq_adjoint,←occupation_adjoint (h i),adjoint_adjoint,add_comm]
  simpa only [eq_comm (a:=j)] using a

theorem row_norm {h:I→K} (ih:Function.Injective h) (f:I→ℂ) (F:Finset I):
    ‖truncate (fun i=>creator (Γ:=Unit) (h i)) f F‖≤√(∑ i∈F,‖f i‖^2):=by
  classical
  refine (car_field_norm _ (Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_).1
  have k:=finite_mixed (mixed_cre ih) f f F
  simpa only [Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using k

theorem row_pair {h:I→K} (ih:Function.Injective h) (f:I→ℂ) (F:Finset I) (x y:Matter K):
    ‖∑ j∈F,f j*⟪annihilator (h j) x,y⟫‖≤‖x‖*(√(∑ j∈F,‖f j‖^2)*‖y‖):=by
  let R:=truncate (fun i=>creator (Γ:=Unit) (h i)) f F
  have e:⟪x,R y⟫=∑ j∈F,f j*⟪annihilator (h j) x,y⟫:=by
    simp only [R,truncate,ContinuousLinearMap.sum_apply,smul_apply,inner_sum,
      inner_smul_right,←occupation_adjoint,adjoint_inner_right]
  rw [←e]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    ((R.le_opNorm y).trans (mul_le_mul_of_nonneg_right (row_norm ih f F) (norm_nonneg _))) (norm_nonneg _))

end Band

end UV.WilsonForm
