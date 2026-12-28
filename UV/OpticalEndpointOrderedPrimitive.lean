import UV.OpticalEndpointOrderedCharacteristic
import UV.OpticalEndpointPhases

/-! Recover the original temporal source from the endpoint convention. Coboundaries telescope on cycles, leaving exactly the two canonical charges on open chains. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder
variable (p:M.Path) (z:Photon)
def scalarSite (x:TwoBandPoint) := M.halfG p x.1 z*M.placeWave z.1 x.2
def temporalLink (x y:TwoBandPoint) := (if z.1=0 then 0 else
  scalarEnd (M.aperture p) x.1 y.1 z.2 (M.momentum z.1)/(‖M.momentum z.1‖:ℂ))*M.placeWave z.1 x.2

theorem temporal_step (x y:TwoBandPoint) (hy:y.1∈Icc (0:ℝ) M.T) (n:LiftIndex) :
    M.sourceWave p (y.1,x.2,y.2) n z none=M.temporalLink p z x y+
      M.scalarSite p z x-M.scalarSite p z y := by
  rw [sourceWave,M.clip_self hy,temporalLink,←M.gauss_link]
  simp only [face,tip,Bool.false_eq_true,if_false,scalarSite]
  ring

theorem temporal_cycle {a:ℕ} (x:Idx a→TwoBandPoint) (h:∀ i,(x i).1∈Icc (0:ℝ) M.T)
    (n:Idx a→LiftIndex) :
    (∑ i,M.sourceWave p ((x (i+1)).1,(x i).2,(x (i+1)).2) (n i) z none)=
      ∑ i,M.temporalLink p z (x i) (x (i+1)) := by
  have q (i:Idx a):=M.temporal_step p z (x i) (x (i+1)) (h _) (n i)
  simp_rw [q,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [show (∑ i,M.scalarSite p z (x (i+1)))=∑ i,M.scalarSite p z (x i) from
    Equiv.sum_comp (Equiv.addRight (1:Idx a)) (fun i=>M.scalarSite p z (x i))]
  ring

theorem temporal_open (a:ℕ) (x:ℕ→TwoBandPoint) (h:∀ i,(x i).1∈Icc (0:ℝ) M.T)
    (n:ℕ→LiftIndex) :
    (∑ i∈Finset.range a,M.sourceWave p ((x (i+1)).1,(x i).2,(x (i+1)).2) (n i) z none)=
      (∑ i∈Finset.range a,M.temporalLink p z (x i) (x (i+1)))+
      M.scalarSite p z (x 0)-M.scalarSite p z (x a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,M.temporal_step p z (x a) (x (a+1)) (h _)]
    ring

theorem gauss_zero_fixed (a:Address) (n:LiftIndex) (ν:ℝ) :
    M.sourceWave p a n (0,ν) none=0 := by
  simp [sourceWave,face,tip,halfG]

end Model

end UV.OpticalMoment
