import UV.RelativisticFlightTowerExtraction

/-! Exact neutrality for any additive grading attached to each momentum block. In particular this includes momentum and electric charge, without a finite-level interpolation assumption. -/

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

def side (d:Bool) (y:G):G:=if d then -y else y
def gradeOf (s:Finset Free):G:=∑ i∈s,side (hole i.2) (γ i.1)
def sector (v:Field) (r:G):Prop:=∀ s,gradeOf γ s≠r→v (s,())=0

theorem remove_grade {s:Finset Free} {k:Site} {i:Label} (h:(k,i)∈s):
    gradeOf γ (s.erase (k,i))=gradeOf γ s-side (hole i) (γ k):=by
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ _ h

theorem switch_grade {y:G} {b d:Bool} (h:b≠d):side b y= -side d y:=by
  cases b <;> cases d <;> simp_all [side]

theorem neutral (v:Field) (e:∀ j,D.destroy M j v=0):sector γ v 0:=by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih=>
    intro y
    have a:s.Nonempty:=by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at y
      exact y (by simp [gradeOf])
    obtain ⟨⟨k,i⟩,h⟩:=a
    let t:=s.erase (k,i)
    have z (l:Label) (u:hole l≠hole i):star (lower (k,l)) v (t,())=0:=by
      rw [star_eq_adjoint,lower,occupation_adjoint,creator_apply]
      by_cases w:(k,l)∈t
      · rw [toggle,if_pos w,ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset h)),
          mul_zero]
        rw [remove_grade γ w,show t=s.erase (k,i) by rfl,remove_grade γ h,
          switch_grade u,sub_neg_eq_add,sub_add_cancel]
        exact y
      rw [if_neg w,zero_mul]
    have r:=Sea.recover v (k,i) t (Finset.notMem_erase _ _)
    rw [D.removal_zero M k t (hole i) v e z _ rfl,mul_zero] at r
    simpa only [t,Finset.insert_erase h] using r

end Hop
end Tower
end Model
end UV.OpticalMoment
