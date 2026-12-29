import UV.RelativisticFlightTowerIntertwine
import UV.RelativisticFlightTowerSeed

/-! Every reducing projection in the commutant of the elementary annihilators is scalar. This also proves completeness of the dressed occupation basis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
namespace Model.Tower.Sea
local notation "sg" => UV.ThermalPair.Occupation.sign
variable {J:Type} [LinearOrder J]

theorem scalar (K:Submodule ℂ (F J)) [K.HasOrthogonalProjection]
    (h:∀ i:J,inter K.starProjection (lower i)):
    ∃ c:ℂ,∀ v:F J,K.starProjection v=c • v:=by
  have a (i:J) (v:F J):K.starProjection (lower i v)=lower i (K.starProjection v):=
    h i false v
  have b:=only_empty (K.starProjection (seed J)) fun i=>by rw [←a,empty_seed,map_zero]
  let c:=K.starProjection (seed J) (∅,())
  change K.starProjection (seed J)=c • seed J at b
  refine ⟨conj c,?_⟩
  intro v
  ext ⟨s,x⟩
  cases x
  change K.starProjection v (s,())=conj c*v (s,())
  induction s using Finset.induction_on generalizing v with
  | empty=>
    rw [←read_seed,←K.inner_starProjection_left_eq_right,b,inner_smul_left,read_seed]
  | @insert i s hi ih=>
    rw [recover _ i s hi,recover v i s hi,←a,ih,mul_left_comm]

theorem total {L:Type} [LinearOrder L] {B:L→F J→L[ℂ]F J} (u:F J)
    (n:‖u‖=1) (h:∀ i:J,inter (cyclic B u) (lower i)):
    ⊤ ≤ (Submodule.span ℂ (range (ket B u))).topologicalClosure:=by
  letI : CompleteSpace (hull B u):=(show IsClosed (hull B u:Set (F J)) from isClosed_closure).completeSpace_coe
  obtain ⟨c,g⟩:=scalar (hull B u) h
  have f:(hull B u).starProjection u=u:=by
    apply Submodule.starProjection_eq_self_iff.mpr
    simpa only [start] using inside (A:=B) u ∅
  have y:c=1:=by
    rw [g,←one_smul ℂ u] at f
    have z:u≠0:=by intro e;rw [e,norm_zero] at n;exact zero_ne_one n
    exact (smul_left_injective ℂ z) (by simpa only [one_smul] using f)
  intro v _
  apply (Submodule.starProjection_eq_self_iff (K:=hull B u)).mp
  rw [g,y,one_smul]

end Model.Tower.Sea
end UV.OpticalMoment
