import UV.RelativisticFlightTowerBandSum

/-! The expected number of excited band modes in the onsite vacuum is exactly the cross-polarization sum. It supplies the normalizable band vacuum. -/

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

theorem band_cost (j:D.Mode M):‖D.destroy M j (seed Free)‖^2=D.loss M j:=by
  let f (i:Label):=D.weight M j i • elementary j.1 (D.occupied M j) i (seed Free)
  have h (i l:Label) (e:i≠l):⟪f i,f l⟫=0:=by
    have z:(j.1,i)≠(j.1,l):=by simp [e]
    unfold f
    rw [inner_smul_left,inner_smul_right]
    by_cases p:hole i=D.occupied M j
    · simp [elementary,p,empty_seed]
    by_cases q:hole l=D.occupied M j
    · simp [elementary,q,empty_seed]
    simp [elementary,p,q,Sea.distinct z]
  have g:=expense f _ (D.act_sum M j (seed Free)) h
  rw [←g.tsum_eq]
  apply tsum_congr
  intro i
  have p:‖D.weight M j i‖=‖⟪D.onsite i,D.modes M (M.charged j.1) j.2⟫‖:=by
    unfold weight
    split
    · rfl
    rw [Complex.norm_conj];rfl
  change ‖f i‖^2=if hole i=D.occupied M j then 0 else ‖D.entry M j i‖^2
  by_cases q:hole i=D.occupied M j
  · simp [f,elementary,q,empty_seed]
  rw [if_neg q]
  unfold f elementary
  rw [if_neg q,norm_smul,Sea.unit_one,mul_one,p]
  rfl

theorem vacuum:∃ v:Field,‖v‖=1 ∧ ∀ j,D.destroy M j v=0:=by
  apply (D.car M).vacuum (seed Free) norm_seed
  simp only [D.band_cost]
  exact D.loss_finite M

def ground:Field:=(D.vacuum M).choose

theorem normalized:‖D.ground M‖=1:=(D.vacuum M).choose_spec.1
theorem silent (j:D.Mode M):D.destroy M j (D.ground M)=0:=(D.vacuum M).choose_spec.2 j

def fockBasis:HilbertBasis (Finset (D.Mode M)) ℂ Field:=
  HilbertBasis.mk ((D.car M).words _ (D.silent M) (D.normalized M))
    (D.all_states M _ (D.normalized M) (D.silent M))

theorem occupation (p:Finset (D.Mode M)):
    D.fockBasis M p=ket (D.destroy M) (D.ground M) p:=by
  rw [fockBasis,HilbertBasis.coe_mk]

end Hop
end Tower
end Model
end UV.OpticalMoment
