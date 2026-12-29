import UV.RelativisticFlightTowerThreshold
import UV.OpticalEndpointLightAtoms

/-! The nonzero neutral momentum bound holds for all square-summable responses in the original occupation space. Every excited word in its spectral law individually obeys the bound. -/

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

open UV.RadialLight
theorem separated {v u:Field} {r t:G} (p:sector γ v r) (q:sector γ u t) (e:r≠t):
    ⟪v,u⟫=0:=by
  rw [lp.inner_eq_tsum]
  apply HasSum.tsum_eq
  convert (hasSum_zero (β:=Finset Free × Unit) (α:=ℂ)) using 1
  funext ⟨s,_⟩
  by_cases y:gradeOf γ s=r
  · rw [q s (y.symm ▸ e),inner_zero_right]
  rw [p s y,inner_zero_left]

theorem carries {v:Field} {r:G} (h:sector γ v r) (p:D.Config M)
    (q:⟪D.fockBasis M p,v⟫≠0):(∑ j∈p,D.label M γ j)=r:=
  Classical.byContradiction fun e=>q (separated γ (D.sectors M γ p) h e)

def strength (v:Field) (p:D.Config M):=‖⟪D.fockBasis M p,v⟫‖^2
def response (v:Field):Measure ℝ:=Atoms.law (D.above M) (D.strength M v)

theorem total_response (v:Field):
    D.response M v univ=ENNReal.ofReal (‖v‖^2):=by
  have y:HasSum (D.strength M v) (‖v‖^2):=by
    simpa only [strength,HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map] using
      Sea.square ((D.fockBasis M).repr v)
  rw [response,Atoms.law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have nn:∀ i,0≤D.strength M v i:=fun _=>sq_nonneg _
  rw [←ENNReal.ofReal_tsum_of_nonneg nn y.summable,y.tsum_eq]

theorem neutral_response (v:Field) (P:S) (h:P≠0) (n:sector (fun _=>(1:ℤ)) v 0)
    (k:sector M.momentum v P):
    ∀ᵐ z ∂D.response M v,√(‖P‖^2+4*M.m^2)≤z:=by
  refine Atoms.above _ _ fun p hp=>?_
  have g:⟪D.fockBasis M p,v⟫≠0:=by
    intro e
    exact hp (by simp [strength,e])
  exact D.fixed M p P h (D.carries M _ n p g) (D.carries M _ k p g)

theorem zero_word:D.fockBasis M ∅=D.ground M:=by rw [D.occupation,Sea.start]

theorem zero_only (p:D.Config M):D.above M p=0 ↔ p=∅:=by
  by_cases c:p=∅
  · simp [c,above]
  have a:0<D.above M p:=Finset.sum_pos (fun j _=>abs_pos.mpr (D.nonzero M _ _))
    (Finset.nonempty_iff_ne_empty.mpr c)
  simp [c,a.ne']

end Hop
end Tower
end Model
end UV.OpticalMoment
