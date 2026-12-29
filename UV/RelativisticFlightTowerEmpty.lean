import UV.RelativisticFlightTowerCAR

/-! Clearing one slot is an orthogonal projection. It preserves every other empty slot and contracts every other occupation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [DecidableEq J] {A:J→H→L[ℂ]H} (a:CAR A)

def clearSlot (A:J→H→L[ℂ]H) (i:J) (v:H):=v-star (A i) (A i v)

include a

theorem CAR.split (i:J) (v:H):star (A i) (A i v)+A i (star (A i) v)=v:=by
  have h:=a.mixed i i
  rw [if_pos rfl] at h
  exact congrArg (fun f:H→L[ℂ]H=>f v) h

theorem CAR.cleared (i:J) (v:H):A i (clearSlot A i v)=0:=by
  have h:=a.split i (A i v)
  rw [a.sq,map_zero,zero_add] at h
  rw [clearSlot,map_sub,h,sub_self]

omit a [DecidableEq J] in
theorem CAR.empty_inner (i:J) (v w:H) (e:A i w=0):⟪w,clearSlot A i v⟫=⟪w,v⟫:=by
  rw [clearSlot,inner_sub_right,star_eq_adjoint,adjoint_inner_right,e,inner_zero_left,sub_zero]

theorem CAR.drop (i:J) (v:H):‖clearSlot A i v‖^2=‖v‖^2-‖A i v‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),CAR.empty_inner (A:=A) i v _ (a.cleared i v)]
  rw [clearSlot,inner_sub_left,star_eq_adjoint,adjoint_inner_left,map_sub,
    ←norm_sq_eq_re_inner,←norm_sq_eq_re_inner]

theorem CAR.other (i j:J) (e:j≠i) (v:H):A j (clearSlot A i v)=clearSlot A i (A j v):=by
  rw [clearSlot,map_sub,a.off j i e,a.flip j i,map_neg,neg_neg,clearSlot]

theorem CAR.less (i j:J) (e:j≠i) (v:H):‖A j (clearSlot A i v)‖^2≤‖A j v‖^2:=by
  rw [a.other i j e,a.drop]
  exact sub_le_self _ (sq_nonneg _)

end Model.Tower.Sea
end UV.OpticalMoment
