import UV.OpticalEndpointShiftLoopLattice
import UV.OpticalEndpointShiftVacuum

/-! Identification of the opened unmarked-loop series, with its indistinguishability factor, with the precise denominator of the twisted vacuum. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping

theorem opened_loops (l:ℤ) (q:M.History) {n:ℕ} (z:Rings n) :
    (∏ i,M.loopTrace l q (z i))/(n.factorial:ℂ)=ringCost z *
      ∫ y,∏ i,M.movingReturn q l (z i) (y i) ∂seamCubeMeasure n M.slab := by
  simp only [loopTrace,integral_const_mul,Finset.prod_mul_distrib,ringCost,seamCubeMeasure]
  rw [integral_fintype_prod_eq_prod (f:=fun i=>M.movingReturn q l (z i))]
  ring

theorem stock_series (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (hp:M.inside q.1) :
    HasSum (fun n=>∫ z:Rings n,ringCost z *
      (∫ y,∏ i,M.movingReturn q l (z i) (y i) ∂seamCubeMeasure n M.slab) ∂M.ringLaw n)
      (M.stock l 1 q) := by
  simpa only [M.opened_loops] using M.stock_loops hb small l q hp

theorem shifted_vacuum_series (hb:M.E.b=0) (small:2*|M.g|<M.m) (D:BundleGap) (k:D.Sector)
    (v w:RadialL2) :
    ∀ᵐ q ∂M.geometry,M.inside q.1→
      HasSum (fun n=>(exp (-(energy*M.T)):ℂ)*(M.winding (D.freq k.val) q*
        (conj (read v (q.1.val 0))*
          (∫ z:Rings n,ringCost z *
            (∫ y,∏ i,M.unscaled.movingReturn q D.jump (z i) (y i) ∂seamCubeMeasure n M.slab)
              ∂M.unscaled.ringLaw n)*read w (q.1.val M.T)))) (M.windVac hb D k v w q) := by
  filter_upwards [M.windVac_identity hb D k v w] with q h
  intro hp
  rw [h]
  exact ((((M.unscaled.stock_series hb small D.jump q hp).mul_left _).mul_right _).mul_left _).mul_left _

end Model

end UV.OpticalMoment
