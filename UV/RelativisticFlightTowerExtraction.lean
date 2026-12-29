import UV.RelativisticFlightTowerBandEmpty
import UV.RelativisticFlightTowerRemoval

/-! Taking a coefficient in the dressed vacuum equations. When all opposite-sign additions vanish, transversality forces every same-sign removal to vanish. -/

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

def selectRow (k:Site) (s:Finset Free) (d:Bool) (v:Field):ℓ²(Label,ℂ):=by
  refine ⟨fun i=>if hole i=d then Sea.orient d (lower (k,i) v (s,())) else 0,?_⟩
  apply reduction _ (Sea.ins k) v s
  intro i
  split
  · rw [orient_norm]
  rw [norm_zero]; exact norm_nonneg _

theorem extract (k:Site) (s:Finset Free) (d:Bool) (v:Field)
    (e:∀ j,D.destroy M j v=0)
    (h:∀ i,hole i≠d→star (lower (k,i)) v (s,())=0)
    (j:D.index M (M.charged k)) (g:D.filled M (M.charged k) j=d):
    ⟪D.modes M (M.charged k) j,D.onsite.repr.symm (selectRow k s d v)⟫=0:=by
  rw [←D.onsite.repr.inner_map_map,D.onsite.repr.apply_symm_apply]
  have t:=Sea.coefficient (D.act_sum M ⟨k,j⟩ v) s
  rw [e] at t
  refine (lp.hasSum_inner ..).unique ?_
  have z:HasSum (fun i=>D.weight M ⟨k,j⟩ i * elementary k d i v (s,())) 0:=by
    simpa only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,occupied,g,lp.coeFn_zero,Pi.zero_apply] using t
  have w (i:Label):elementary k d i v (s,())=
      if hole i=d then lower (k,i) v (s,()) else 0:=by
    unfold elementary
    split
    · rfl
    next y=>exact h i y
  have y:HasSum (fun i=>Sea.orient d (D.weight M ⟨k,j⟩ i * elementary k d i v (s,()))) 0:=by
    cases d
    · exact z
    have m:=z.star
    rw [star_zero] at m
    exact m
  convert y using 1
  funext i
  rw [w,HilbertBasis.repr_apply_apply,RCLike.inner_apply]
  change (if hole i=d then Sea.orient d (lower (k,i) v (s,())) else 0) *
    conj (D.entry M ⟨k,j⟩ i)=_
  have q:D.occupied M ⟨k,j⟩=d:=g
  rw [weight,q]
  by_cases l:hole i=d <;> cases d <;> simp [Sea.orient,l,mul_comm]

theorem removal_zero (k:Site) (s:Finset Free) (d:Bool) (v:Field)
    (e:∀ j,D.destroy M j v=0)
    (h:∀ i,hole i≠d→star (lower (k,i)) v (s,())=0)
    (i:Label) (p:hole i=d):lower (k,i) v (s,())=0:=by
  have t:=D.transverse M (M.charged k) (D.onsite.repr.symm (selectRow k s d v)) d
    (fun l hl=>by rw [←D.onsite.repr_apply_apply,D.onsite.repr.apply_symm_apply]
                  exact if_neg hl)
    (D.extract M k s d v e h)
  have w:=congrArg (fun z:D.Space=>D.onsite.repr z i) t
  cases d <;> simpa [selectRow,p,Sea.orient] using w

end Hop
end Tower
end Model
end UV.OpticalMoment
