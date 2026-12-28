import UV.OpticalEndpointShiftCycleSum
import UV.OpticalEndpointShiftSeries

/-! The counting factor for indistinguishable cycles. All individual cycle labels, times, lengths and lattice momenta are integrated before the radial average. -/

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
variable {n:ℕ}

abbrev Rings (n:ℕ) := Fin n→Cycle
abbrev ringLaw (n:ℕ) := Measure.pi (fun _:Fin n=>M.cycles)
def ringPrice (p:M.Path) (z:Rings n) := (∏ i,M.loopPrice p (z i))/(n.factorial:ℝ)

theorem ring_nn (p:M.Path) (z:Rings n) : 0≤M.ringPrice p z :=
  div_nonneg (Finset.prod_nonneg (fun _ _=>M.loopPrice_nn ..)) (by positivity)
theorem rings_sf (small:2*|M.g|<M.m) (n:ℕ) : SigmaFinite (M.ringLaw n) := by
  letI:=M.cycles_sigma small
  unfold ringLaw
  infer_instance

theorem ring_sum (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→
      (∑' n,∫⁻ z,ENNReal.ofReal (M.ringPrice p z) ∂M.ringLaw n) ≤
        ENNReal.ofReal (exp (C*M.B p)) := by
  letI:=M.cycles_sigma small
  obtain ⟨C,c,b⟩:=M.cycle_integral small
  refine ⟨C,c,fun p hp=>?_⟩
  obtain ⟨i,h⟩:=b p hp
  let x:=∫ u,M.loopPrice p u ∂M.cycles
  have a:0≤x:=integral_nonneg (M.loopPrice_nn p)
  have l:=NormedSpace.expSeries_div_hasSum_exp ℝ x
  apply le_trans _ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h))
  change _≤ENNReal.ofReal (exp x)
  rw [Real.exp_eq_exp_ℝ,←l.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) l.summable]
  apply le_of_eq
  apply tsum_congr
  intro n
  have r:Integrable (fun z:Rings n=>∏ i,M.loopPrice p (z i)) (M.ringLaw n):=
    Integrable.fintype_prod (μ:=fun _:Fin n=>M.cycles) (f:=fun _=>M.loopPrice p) (fun _=>i)
  erw [←ofReal_integral_eq_lintegral_ofReal (r.div_const (n.factorial:ℝ))
    (ae_of_all _ (M.ring_nn p)),integral_div,integral_fintype_prod_eq_pow,Fintype.card_fin]

def ringCost (z:Rings n) := (∏ i,cycleRoot (z i))/(n.factorial:ℂ)
theorem ringCost_m (n:ℕ) : Measurable (ringCost (n:=n)) := by
  unfold ringCost cycleRoot
  fun_prop

theorem ringCost_bound (z:Rings n) : ‖ringCost z‖≤1/(n.factorial:ℝ) := by
  rw [ringCost,norm_div,norm_prod,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Finset.prod_le_one (fun _ _=>norm_nonneg _)
    (fun _ _=>cycleRoot_small _)) (by positivity)

end Model

end UV.OpticalMoment
