import UV.OpticalAngularVacuumBlock
import UV.OpticalAngularVacuumRadial

/-! A prepared column carries no net charge. The reducing orthogonal projection fixes it and its whole positive-time orbit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

open Lowest UV.ContinueCollarHSIdentity

def Neutral (v:Block n):Prop:=∀ x:C (Occupied n),
    ⟪v,entrance quartic n (zeroCharge n x)⟫=⟪v,entrance quartic n x⟫

theorem radial_neutral (n:ℕ) (v:RadialL2):Neutral (radialKet v n):=by
  intro x
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(radial_mem v n).coeFn_toLp,quartic.lift_rep (embed (fibres n)) (zeroCharge n x),
    quartic.lift_rep (embed (fibres n)) x] with r a b c
  simp only [radialKet,Decay.entrance,a,b,c,Chart.field,wave,radialEmpty,inner_smul_left,
    inner_smul_right,←Complex.coe_smul,basis_pair,embed_at,zeroCharge,keep_at,cut_at]
  simp [sector,vac,neutral,net]

theorem angular_neutral_ket (n:ℕ) (v:Model.State) (j:ℤ):Neutral (FlightVacuum.ket v n j):=
  keep_empty v j

theorem fixed_iff {P:Block n→L[ℂ]Block n} (a:IsSelfAdjoint P)
    (r:∀ x,P (entrance quartic n x)=entrance quartic n (zeroCharge n x))
    (d:DenseRange (entrance quartic n)) (v:Block n):P v=v ↔ Neutral v:=by
  constructor
  · intro k x
    rw [←r,←a.adjoint_eq,ContinuousLinearMap.adjoint_inner_right,k]
  intro k
  apply ext_inner_right ℂ
  intro y
  refine d.induction_on y (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) ?_
  intro x
  rw [←ContinuousLinearMap.adjoint_inner_right,a.adjoint_eq,r,k x]

variable (δ θ:ℝ) (l j:ℤ) (a:allowed M δ) (b:Separated δ θ l j)

theorem stable:
    let c:=operatorBlock M e h δ θ l j a b
    let B:=shift M e h δ a
    ∀ v:Block n,Neutral v→∀ t:ℝ,Neutral (evolve c B t v):=by
  intro c B v k t
  obtain ⟨_,_,P,f,_,r,w⟩:=physical_block M e h δ θ l j a b
  have d:=(block_trial M e h δ θ l j a b).total
  apply (fixed_iff f r d _).mp
  have q:=DFunLike.congr_fun (w t).eq v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,(fixed_iff f r d v).mpr k] at q
  exact q.symm

end UV.WilsonForm.AngularVacuum
