import UV.MagneticConversionMom
import UV.PauliFierzInverse

/-! Translation covariance alone forces invariance of every momentum cut. This avoids presupposing the interacting joint spectral support. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
namespace Free
variable (F:Free μ)

def Away (v:X) (s:Set S) := ∀ᵐ x ∂μ,F.P x∈s→v x=0

theorem mom_eq {s:Set S} (hs:MeasurableSet s) (v:X) :
    F.momentum v s=0 ↔ F.Away v s:=by
  rw [momentum,Measure.map_apply F.Pm hs,withDensity_apply _ (F.Pm hs),
    lintegral_eq_zero_iff' (weight_m v).restrict,Away,EventuallyEq,ae_restrict_iff' (F.Pm hs)]
  simp [weight,ENNReal.ofReal_eq_zero,le_iff_eq_or_lt,not_lt.mpr (sq_nonneg _)]

variable {R:Lp ℂ 2 μ→L[ℂ] Lp ℂ 2 μ} (a:IsSelfAdjoint R)
  (move:∀ c v,R (F.U c v)=F.U c (R v))
include a move

theorem polarize (v:X):
    F.momentum (R (R v)+v) =
    F.momentum (R (R v)-v)+(F.momentum (R v)+F.momentum (R v))+
      (F.momentum (R v)+F.momentum (R v)):=by
  apply Measure.ext_of_charFun
  funext c
  simp only [char_plus,F.char,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  have h :⟪R (R v),F.U c v⟫=⟪R v,F.U c (R v)⟫:=by
    rw [PauliFierz.Spectral.swap a,move]
  have g :⟪v,F.U c (R (R v))⟫=⟪R v,F.U c (R v)⟫:=by
    rw [←move c (R v),←PauliFierz.Spectral.swap a]
  rw [h,g];ring

theorem preserve {v:X} {s:Set S} (m:MeasurableSet s) (h:F.Away v s):F.Away (R v) s:=by
  have e:F.momentum (R (R v)+v) s=F.momentum (R (R v)-v) s:=by
    simp only [momentum,Measure.map_apply F.Pm m,withDensity_apply _ (F.Pm m)]
    refine lintegral_congr_ae ((ae_restrict_iff' (F.Pm m)).mpr ?_)
    filter_upwards [h,Lp.coeFn_add (R (R v)) v,Lp.coeFn_sub (R (R v)) v] with x z p q hx
    unfold weight; rw [p,q,Pi.add_apply,Pi.sub_apply,z hx,add_zero,sub_zero]
  rw [F.polarize a move,Measure.add_apply,Measure.add_apply,Measure.add_apply,add_assoc] at e
  rw [←F.mom_eq m]
  have b:=(ENNReal.add_right_inj (measure_ne_top (F.momentum (R (R v)-v)) s)).mp (e.trans (add_zero _).symm)
  simpa using b

end Free
end UV.Conversion
