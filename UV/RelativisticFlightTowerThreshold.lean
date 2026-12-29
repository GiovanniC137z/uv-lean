import UV.RelativisticFlightTowerGradeWord

/-! Threshold in signed momentum variables. The harmonic shift cancels exactly in the neutral sector, and the radial excitation contributes to mass before taking the square root. -/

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

abbrev Config:=Finset (D.Mode M)
def q (j:D.Mode M):ℤ:=D.label M (fun _=>1) j
def ray (j:D.Mode M):S:=D.label M M.charged j
def transferred (j:D.Mode M):S:=D.label M M.momentum j
def energy (j:D.Mode M):=|D.band M (M.charged j.1) j.2|
def above (p:D.Config M):=∑ j∈p,D.energy M j

theorem scalar_shift (j:D.Mode M):D.ray M j=D.transferred M j+D.q M j • M.bias:=by
  unfold ray transferred label q
  simp only [label,side,charged]
  cases D.occupied M j <;> simp [add_comm]

theorem bound (j:D.Mode M):MassTower.energy M.m (D.ray M j)≤D.energy M j:=by
  have g:= (D.acts M (M.charged j.1) j.2).2
  unfold ray label side
  split
  · unfold MassTower.energy RevisionPairThreshold.massiveEnergy
    rw [norm_neg];exact g
  exact g

theorem fixed (p:D.Config M) (P:S) (h:P≠0)
    (c:(∑ j∈p,D.q M j)=0) (r:(∑ j∈p,D.transferred M j)=P):
    √(‖P‖^2+4*M.m^2)≤D.above M p:=by
  have y:2≤p.card:=by
    by_contra! t
    have b:p.card=0 ∨ p.card=1:=by omega
    rcases b with a|a
    · rw [Finset.card_eq_zero.mp a,Finset.sum_empty] at r
      exact h r.symm
    obtain ⟨j,z⟩:=Finset.card_eq_one.mp a
    rw [z,Finset.sum_singleton,q,label,side] at c
    split at c <;> norm_num at c
  have e:(∑ j∈p,D.ray M j)=P:=by
    simp_rw [D.scalar_shift M]
    rw [Finset.sum_add_distrib,←Finset.sum_smul,c,zero_smul,add_zero,r]
  rw [←e]
  exact (RevisionPairThreshold.blocked_pair_threshold p (D.ray M) M.hm.le y).trans
    (Finset.sum_le_sum fun j _=>D.bound M j)

theorem free_threshold (P:S) (i j:State):
    IsLeast (range (fun k:S=>MassTower.energy (D.mass M i) k+MassTower.energy (D.mass M j) (P-k)))
      (√(‖P‖^2+(D.mass M i+D.mass M j)^2)):=
  MassTower.pair_threshold P (D.mass_pos M i) (D.mass_pos M j)

end Hop
end Tower
end Model
end UV.OpticalMoment
