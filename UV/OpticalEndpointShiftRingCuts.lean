import UV.OpticalEndpointShiftExponential

/-! Every unmarked cycle has its own two time ends. The factorial for the full vacuum and the signed cyclic factor per return are included before taking absolute values. -/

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

def ringPorts (p:M.Path) (z:Rings n) : Ports n :=
  ⟨fun i=>M.cycleOut p (z i),fun i=>M.cycleBack p (z i)⟩

theorem ring_regular {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {z:Ω→Rings n}
    (m:Measurable p) (h:Measurable z) :
    Ports.regular (fun x=>M.ringPorts (p x) (z x)) := by
  have b (i:Fin n):=M.cycle_m m ((measurable_pi_apply i).comp h)
  exact ⟨fun i=>(b i).1,fun i=>(b i).2⟩

theorem ring_valid (hb:M.E.b=0) (p:M.Path) (z:Rings n) : (M.ringPorts p z).valid := by
  have b (i:Fin n):=M.cycle_m (p:=fun _:Unit=>p) (q:=fun _=>z i) measurable_const measurable_const
  have m:Measurable (fun t:ℝ=>((),t)):=measurable_const.prodMk measurable_id
  constructor
  · intro i
    change proper (M.cycleOut p (z i))
    exact ⟨(b i).1.comp (f:=fun t:ℝ=>((),t)) m,|M.g|,M.cycleOut_le hb p (z i)⟩
  · intro i
    change proper (M.cycleBack p (z i))
    exact ⟨(b i).2.comp (f:=fun t:ℝ=>((),t)) m,‖M.vHop p (z i).2.2.1 (z i).2.1‖,
      M.cycleBack_le hb p (z i)⟩

theorem ring_payment (hb:M.E.b=0) (p:M.Path) (z:Rings n) :
    ‖ringCost z‖*(M.ringPorts p z).cost M.T≤M.ringPrice p z := by
  have h:(M.ringPorts p z).cost M.T ≤ ∏ i,M.loopPrice p (z i) :=
    Finset.prod_le_prod (fun _ _=>edge_nn ..) (fun i _=>M.cycle_edge hb p (z i))
  exact (mul_le_mul (ringCost_bound z) h (Ports.cost_nn ..) (by positivity)).trans_eq
    (by rw [ringPrice,div_mul_eq_mul_div,one_mul])

end Model

end UV.OpticalMoment
