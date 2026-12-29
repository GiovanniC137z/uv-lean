import UV.RelativisticFlightTowerCAR

/-! Norm convergence and linear continuity of the complete field expansion. This permits the inverse basis change in the operator algebra. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [DecidableEq J] {A:J→H→L[ℂ]H} (a:CAR A)

omit [DecidableEq J] in
theorem square (f:ℓ²(J,ℂ)):HasSum (fun j=>‖f j‖^2) (‖f‖^2):=by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) f

include a in
theorem CAR.series (f:ℓ²(J,ℂ)):HasSum (fun i=>f i • A i) (field A f):=
  (smear_summable a.mixed (square f).summable).hasSum

def smeared (a:CAR A):ℓ²(J,ℂ)→L[ℂ](H→L[ℂ]H):=
  let L:ℓ²(J,ℂ)→ₗ[ℂ](H→L[ℂ]H):=
    { toFun:=fun f=>field A f
      map_add':=by
        intro f g
        refine ((a.series (f+g)).unique ?_)
        simpa only [lp.coeFn_add,Pi.add_apply,add_smul] using (a.series f).add (a.series g)
      map_smul':=by
        intro c f
        refine ((a.series (c • f)).unique ?_)
        simpa only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_smul] using (a.series f).const_smul c }
  L.mkContinuous 1 fun f=>by
    rw [one_mul]
    have h:=field_square a.mixed (square f).summable
    rw [(square f).tsum_eq] at h
    simpa only [Real.sqrt_sq (norm_nonneg f)] using
      (UV.ThermalPair.car_field_norm _ (sq_nonneg _) h).1

theorem at_basis (a:CAR A) (i:J):smeared a (lp.single 2 i 1)=A i:=by
  refine (a.series (lp.single 2 i 1)).unique ?_
  have g:(fun j=>(lp.single 2 i 1:ℓ²(J,ℂ)) j • A j)=fun j=>if j=i then A i else 0:=by
    funext j
    by_cases h:j=i
    · subst j;simp
    simp [h]
  rw [g]
  exact hasSum_ite_eq i _

end Model.Tower.Sea
end UV.OpticalMoment
