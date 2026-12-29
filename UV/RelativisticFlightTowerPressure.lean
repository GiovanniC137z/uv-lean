import UV.RelativisticFlightTowerLog
import UV.RelativisticFlightTowerBulk

/-! The actual product of strictly positive one-mode Fredholm amplitudes and the thermodynamic limit of its logarithm per ordinary spatial volume. -/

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
open UV.FixedShell
open UV.Flight
variable {b:ℕ}
namespace Hop
variable (D:Hop)
variable (M:Model)

variable {d:Fin 3→ℝ} (hd:∀ i,0<d i) (y:S)

def box (d:Fin 3→ℝ) (y:S):=exp (∑' k,D.freeLog M (Grid.point d y k))
theorem box_pos:0<D.box M d y:=exp_pos _
include hd in
theorem sum_log:Summable (fun k=>D.freeLog M (Grid.point d y k)):=by
  obtain ⟨B,_,b⟩:=D.log_price M
  exact (((Grid.clipped hd y (show ((3:ℕ):ℝ)<4 by norm_num)).1.mul_left B).of_norm_bounded
    (fun k=>b _))

include hd in
theorem product:HasProd (fun k=>D.Z M (Grid.point d y k)) (D.box M d y):=by
  have h:=(continuous_exp.tendsto _).comp (D.sum_log M hd y).hasSum
  change Tendsto (fun s:Finset Site=>exp (∑ j∈s,D.freeLog M (Grid.point d y j))) atTop
    (𝓝 (D.box M d y)) at h
  simpa only [HasProd,Real.exp_sum,freeLog,Real.exp_log (D.zpos M _)] using h

theorem bulk_log:Integrable (D.freeLog M):=by
  obtain ⟨B,_,b⟩:=D.log_price M
  have s:Integrable (Grid.shell (N:=3) 4):=integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  exact (s.const_mul B).mono' (D.log_c M).aestronglyMeasurable (ae_of_all _ b)

def boxVolume (d:Fin 3→ℝ):=∏ i,2*π/d i
theorem pressure {J:Type} {l:Filter J} [l.IsCountablyGenerated] (Δ:J→Fin 3→ℝ)
    (z:J→S) (a:∀ j i,0<Δ j i) (m:∀ i,Tendsto (fun j=>Δ j i) l (𝓝 0)):
    Tendsto (fun j=>log (D.box M (Δ j) (z j))/boxVolume (Δ j)) l
      (𝓝 ((∫ x,D.freeLog M x)/(2*π)^3)):=by
  obtain ⟨B,h,b⟩:=D.log_price M
  have g:=(Grid.limit z a m _ (D.log_c M) (by norm_num) h b).div_const ((2*π)^3)
  apply g.congr
  intro j
  simp only [box,Real.log_exp,boxVolume,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,div_div_eq_mul_div]
  ring

end Hop
end Tower
end Model
end UV.OpticalMoment
