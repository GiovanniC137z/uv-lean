import UV.RelativisticFlightTowerGradeZero

/-! Every finite band word carries exactly the sum of the signed momentum-block labels, including the ground sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)
open Sea UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
local notation "sg" => UV.ThermalPair.Occupation.sign
variable {G:Type} [AddCommGroup G] (γ:Site→G)

def label (j:D.Mode M):G:=side (D.occupied M j) (γ j.1)

theorem raises {v:Field} {r:G} (h:sector γ v r) (k:Site) (d:Bool) (i:Label):
    sector γ (star (elementary k d i) v) (r+side d (γ k)):=by
  intro s m
  unfold elementary
  by_cases g:hole i=d
  · rw [if_pos g,star_eq_adjoint,lower,occupation_adjoint,creator_apply]
    by_cases u:(k,i)∈s
    · rw [toggle,if_pos u,h,mul_zero]
      rw [remove_grade γ u,g]
      exact mt sub_eq_iff_eq_add.mp m
    rw [if_neg u,zero_mul]
  rw [if_neg g,star_star,lower,annihilator_apply]
  by_cases u:(k,i)∈s
  · rw [if_pos u,zero_mul]
  rw [toggle,if_neg u,h,mul_zero]
  rw [gradeOf,Finset.sum_insert u]
  change side (hole i) (γ k)+gradeOf γ s≠r
  rw [switch_grade g,add_comm,←sub_eq_add_neg]
  exact mt sub_eq_iff_eq_add.mp m

theorem pushes {v:Field} {r:G} (h:sector γ v r) (j:D.Mode M):
    sector γ (star (D.destroy M j) v) (r+D.label M γ j):=by
  intro s q
  have a:=(D.operator_sum M j).star
  have b:=Sea.coefficient (a.mapL (apply ℂ Field v)) s
  refine b.unique ?_
  convert (hasSum_zero (β:=Label) (α:=ℂ)) using 1
  funext i
  change (star (D.factorOp M j i) v) (s,())=0
  rw [factorOp,star_smul,ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,
    raises γ h j.1 (D.occupied M j) i s q,smul_zero]

theorem sectors (p:Finset (D.Mode M)):
    sector γ (D.fockBasis M p) (∑ j∈p,D.label M γ j):=by
  rw [D.occupation]
  induction p using Finset.induction_on_min with
  | h0=>
    rw [Sea.start,Finset.sum_empty]
    exact D.neutral M γ _ (D.silent M)
  | step j p h ih=>
    rw [prepend _ j p h,Finset.sum_insert (fun u=>(h _ u).false),add_comm]
    exact D.pushes M γ ih j

end Hop
end Tower
end Model
end UV.OpticalMoment
