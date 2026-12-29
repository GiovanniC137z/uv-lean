import UV.RelativisticFlightSeaDirected
import UV.RelativisticFlightSeaSlide

/-! One distribution of photon marks between a flight and its terminal heat hop. Each spin matrix element, its adjoint and every reciprocal translate are allowed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}

structure HeatFlight (n d:ℕ) where
  leg:M.Transit n
  hop:M.HeatHop n
  y:M.Trial n→S
  m:Measurable y
  upper:Fin d
  lower:Fin d
  adj:Bool

namespace HeatFlight
variable {M} (A:M.HeatFlight n d)
def step (p:M.Shot n) (t:ℝ):=
  flipEntry A.adj (A.hop.avg p.1 t (M.momentum p.2+A.y p.1))
def entry (p:M.Shot n) (x y:SpinTime d):ℂ:=
  if M.ready p.1 ∧ y.1∈Ioc 0 M.T ∧ x.2=A.upper ∧ y.2=A.lower then
    A.leg.value p x.1 y.1*A.step p y.1 else 0

theorem step_m {Z:Type} [MeasurableSpace Z] {p:Z→M.Shot n} {t:Z→ℝ}
    (a:Measurable p) (b:Measurable t):Measurable (fun z=>A.step (p z) (t z)):=by
  have h:=A.hop.avg_m a.fst b (((measurable_of_countable M.momentum).comp a.snd).add
    (A.m.comp a.fst))
  unfold step flipEntry
  split
  · exact Complex.continuous_conj.measurable.comp h
  exact h

theorem entry_m {Z:Type} [MeasurableSpace Z] {p:Z→M.Shot n} {x y:Z→SpinTime d}
    (a:Measurable p) (b:Measurable x) (c:Measurable y):Measurable (fun z=>A.entry (p z) (x z) (y z)):=
  Measurable.ite ((M.ready_m.preimage a.fst).inter ((measurableSet_Ioc.preimage c.fst).inter
    (((measurableSet_singleton A.upper).preimage b.snd).inter ((measurableSet_singleton A.lower).preimage c.snd))))
    ((A.leg.meas a b.fst c.fst).mul (A.step_m a c.fst)) measurable_const

theorem majorant (p:M.Shot n) (h:M.ready p.1) (x y:SpinTime d):
    ‖A.entry p x y‖≤M.tollOf A.leg.fee p.1 h*‖A.hop.avg p.1 y.1 (M.momentum p.2+A.y p.1)‖:=by
  rw [entry]
  split
  · rw [norm_mul,step,flip_price]
    exact mul_le_mul_of_nonneg_right (A.leg.bound p h _ _) (norm_nonneg _)
  rw [norm_zero];exact mul_nonneg (M.amount_nn ..) (norm_nonneg _)

theorem bounded (p:M.Shot n):∃ C:ℝ,0≤C ∧ ∀ x y,‖A.entry p x y‖≤C:=by
  obtain ⟨L,l⟩:=isCompact_Icc.bddAbove_image (M.E.rate_c p.1.1.1)
  by_cases h:M.ready p.1
  · refine ⟨M.tollOf A.leg.fee p.1 h*(M.tollOf A.hop.localFee p.1 h*|L|),
      mul_nonneg (M.amount_nn ..) (mul_nonneg (M.amount_nn ..) (abs_nonneg L)),fun x y=>?_⟩
    by_cases e:y.1∈Ioc 0 M.T
    · have m:=Ioc_subset_Icc_self e
      exact (A.majorant p h x y).trans (mul_le_mul_of_nonneg_left ((A.hop.avg_bound p.1 h m _).trans
        (mul_le_mul_of_nonneg_left ((l (mem_image_of_mem _ m)).trans (le_abs_self L))
          (M.amount_nn ..))) (M.amount_nn ..))
    rw [entry,if_neg (fun w=>e w.2.1),norm_zero]
    exact mul_nonneg (M.amount_nn ..) (mul_nonneg (M.amount_nn ..) (abs_nonneg L))
  exact ⟨0,le_rfl,fun _ _=>by simp [entry,h]⟩
end HeatFlight

end Model

end UV.OpticalMoment
