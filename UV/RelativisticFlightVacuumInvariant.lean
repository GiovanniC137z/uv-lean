import UV.RelativisticFlightVacuumLift
import UV.RelativisticFlightVacuumTrace
import UV.OpticalEndpointFormBlocks

/-! The physical zero-charge subspace reduces every angular transfer. The full family of normal preparations starts there and stays there for positive time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

open Lowest
theorem keep_empty (v:Model.State) (j:ℤ) (x:C (Occupied n)):
    ⟪ket v n j,entrance quartic n (zeroCharge n x)⟫=⟪ket v n j,entrance quartic n x⟫:=by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(empty_mem v n j).coeFn_toLp,quartic.lift_rep (embed (fibres n)) (zeroCharge n x),
    quartic.lift_rep (embed (fibres n)) x] with r a b c
  simp only [ket,Decay.entrance,a,b,c,Chart.field,wave,emptyColumn,inner_smul_left,inner_smul_right,
    ←Complex.coe_smul,basis_pair,embed_at,zeroCharge,keep_at,cut_at]
  simp [sector,vac,neutral,net]

theorem ket_fixed {P:Block n→L[ℂ]Block n} (a:IsSelfAdjoint P)
    (r:∀ x,P (entrance quartic n x)=entrance quartic n (zeroCharge n x))
    (d:DenseRange (entrance quartic n)) (v:Model.State) (j:ℤ):P (ket v n j)=ket v n j:=by
  apply ext_inner_right ℂ
  intro y
  refine d.induction_on y (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) ?_
  intro x
  rw [←ContinuousLinearMap.adjoint_inner_right,a.adjoint_eq,r,keep_empty]

variable (l j:ℤ)
theorem total_preserves:Preserves (zeroCharge n) (totalForm M e h l j):=by
  have t:Preserves (zeroCharge n)
      (shifted (entrance quartic n) (basePart M e n) (hopping M e h) (bound M e h)):=
    charge_form M quartic 0 e M.E.sub h M.g (bound M e h)
  intro x y
  rw [totalForm,totalForm,t,angular_neutral quartic l j,jump_neutral M u e quartic]

def ReducesNeutral:Prop:=
    ∃ P:Block n→L[ℂ]Block n,IsSelfAdjoint P ∧ IsIdempotentElem P ∧
      (∀ x,P (entrance quartic n x)=entrance quartic n (zeroCharge n x)) ∧
      (∀ t,Commute (evolve (realization M e h l j) (bound M e h) t) P) ∧
      ∀ v:Model.State,P (ket v n j)=ket v n j ∧
        ∀ t:ℝ,P (evolve (realization M e h l j) (bound M e h) t (ket v n j))=
          evolve (realization M e h l j) (bound M e h) t (ket v n j)

theorem neutral_evolution:ReducesNeutral M e h l j:=by
  obtain ⟨P,a,i,r,w⟩:=preserving_transfer (realization M e h l j) (zeroCharge n)
    (keep_twice (sector neutral)) (projected_inner quartic (sector neutral)) (total_preserves M e h l j)
  refine ⟨P,a,i,r,w (bound M e h),fun v=>?_⟩
  have k:=ket_fixed a r (flight_trial M e h l j).total v j
  refine ⟨k,fun t=>?_⟩
  have q:=DFunLike.congr_fun (w (bound M e h) t).eq (ket v n j)
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,k] at q
  exact q.symm

end UV.WilsonForm.FlightVacuum
