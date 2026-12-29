import UV.OpticalEndpointFormCreation

/-! The CAR row estimate in arbitrary photon multiplicity, dualized against the actual row of matrix elements. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
variable {I K Γ:Type} [LinearOrder K]

open ContinuousLinearMap

theorem mixed_cre [DecidableEq I] {h:I→K} (ih:Function.Injective h):
    MixedCAR (fun i=>creator (Γ:=Γ) (h i)):=by
  intro i j
  have a:=occupation_mixed (Γ:=Γ) (h j) (h i)
  simp only [star_eq_adjoint,occupation_adjoint,ih.eq_iff] at a
  change star (creator (Γ:=Γ) (h i))*creator (h j)+creator (h j)*star (creator (h i))=_
  rw [star_eq_adjoint,←occupation_adjoint (h i),adjoint_adjoint,add_comm]
  simpa only [eq_comm (a:=j)] using a

theorem row_norm {h:I→K} (ih:Function.Injective h) (f:I→ℂ) (F:Finset I):
    ‖truncate (fun i=>creator (Γ:=Γ) (h i)) f F‖≤√(∑ i∈F,‖f i‖^2):=by
  classical
  refine (car_field_norm _ (Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_).1
  have k:=finite_mixed (mixed_cre (Γ:=Γ) ih) f f F
  simpa only [Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using k

theorem row_pair {h:I→K} (ih:Function.Injective h) (f:I→ℂ) (F:Finset I) (x y:Fock K Γ):
    ‖∑ j∈F,f j*⟪annihilator (h j) x,y⟫‖≤‖x‖*(√(∑ j∈F,‖f j‖^2)*‖y‖):=by
  let R:=truncate (fun i=>creator (Γ:=Γ) (h i)) f F
  have e:⟪x,R y⟫=∑ j∈F,f j*⟪annihilator (h j) x,y⟫:=by
    simp only [R,truncate,ContinuousLinearMap.sum_apply,smul_apply,inner_sum,
      inner_smul_right,←occupation_adjoint,adjoint_inner_right]
  rw [←e]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    ((R.le_opNorm y).trans (mul_le_mul_of_nonneg_right (row_norm (Γ:=Γ) ih f F) (norm_nonneg _))) (norm_nonneg _))

theorem matrix_row {h:I→K} (ih:Function.Injective h) (F:Finset I) (x y:Fock K Γ):
    (∑ j∈F,‖⟪annihilator (h j) x,y⟫‖^2)≤‖x‖^2*‖y‖^2:=by
  let u:=fun j=>⟪annihilator (h j) x,y⟫
  let S:=∑ j∈F,‖u j‖^2
  have hp:0≤S:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have t:=row_pair ih (fun j=>conj (u j)) F x y
  change ‖∑ j∈F,conj (u j)*u j‖≤_ at t
  simp only [Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_sum,Complex.norm_real,
    RCLike.norm_conj] at t
  change ‖S‖≤‖x‖*(√S*‖y‖) at t
  rw [Real.norm_of_nonneg hp] at t
  have z:S≤√S*(‖x‖*‖y‖):=by rwa [mul_left_comm]
  have h0:√S≤‖x‖*‖y‖:=by
    by_contra! w
    have g:0<√S:=lt_of_le_of_lt (by positivity) w
    nlinarith [Real.sq_sqrt hp]
  rw [←mul_pow]
  exact (Real.sq_sqrt hp).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 _)

end Lowest

end UV.WilsonForm
