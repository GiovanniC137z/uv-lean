import UV.OpticalEndpointBundleFields

/-! Joint measurability follows by finite lift sums and pointwise convergence on the full-measure set of good paths. The zero extension outside that set has no physical weight. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical
variable {n:ℕ}

def unusedEntry : Entry Mesh where
  hop _ _ _:=0
  m:=measurable_const
  C:=0
  nn:=le_rfl
  b _ _ _:=le_of_eq norm_zero

structure LiftSeries (n:ℕ) where
  F:M.Trial n→SpinLift
  m:M.liftedFamily F
  amount:∀ u:M.Trial n,M.ready u→ℝ
  valid:∀ u h,M.Widened u.1.1 (amount u h) (F u)

namespace LiftSeries
variable {M} (D:M.LiftSeries n)
def entry (u:M.Trial n) := if h:M.ready u then (D.valid u h).entry h.1 else unusedEntry

theorem entry_read (u:M.Trial n) (h:M.ready u) :
    D.entry u=(D.valid u h).entry h.1 := dif_pos h

theorem cost (u:M.Trial n) (h:M.ready u) :
    M.chargeCost (D.entry u) M.meshLaw ≤ D.amount u h^2*M.spatialConstant*M.B u.1.1 := by
  rw [D.entry_read u h]
  exact (D.valid u h).total h.1

theorem meas : Family D.entry := by
  let W:=M.Trial n × ℝ × Mesh × Mesh
  let f:=fun s:Finset LiftIndex=>fun z:W=>
    if M.ready z.1 ∧ z.2.2.1.1∈M.cell ∧ z.2.2.2.1∈M.cell then
      ∑ k∈s,D.F z.1 z.2.1 z.2.2.1 z.2.2.2 k else 0
  have a:∀ s,Measurable (f s) := fun s=>Measurable.ite
    ((M.ready_m.preimage measurable_fst).inter
      ((M.cell_m.preimage measurable_snd.snd.fst.fst).inter
        (M.cell_m.preimage measurable_snd.snd.snd.fst)))
    (Finset.measurable_sum s (fun k _=>D.m k)) measurable_const
  refine measurable_of_tendsto_metrizable' (atTop:Filter (Finset LiftIndex)) a
    (tendsto_pi_nhds.mpr fun z=>?_)
  by_cases h:M.ready z.1
  · simp only [f,and_iff_right h,entry,dif_pos h,Widened.entry,periodize]
    by_cases b:z.2.2.1.1∈M.cell ∧ z.2.2.2.1∈M.cell
    · simp only [if_pos b]
      exact ((D.valid _ h).sum z.2.1 z.2.2.1 z.2.2.2).of_norm.hasSum
    simp only [if_neg b]
    exact tendsto_const_nhds
  simp only [f,h,false_and,if_false,entry,dif_neg,not_false_eq_true,unusedEntry]
  exact tendsto_const_nhds
end LiftSeries

def LiftData.bare {M:Model} (D:M.LiftData n) : M.LiftSeries n where
  F:=D.F
  m:=D.m
  amount _ _:=D.C*gain 0
  valid u _ := (D.base u).unmarked

end Model

end UV.OpticalMoment
