import UV.OpticalEndpointBundlePeriod

/-! Measurability of the initial unmarked background requires only radial survival. No roughness cutoff occurs in the vacuum. -/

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

variable {M:Model} {n:ℕ} (D:M.LiftData n)

def LiftData.initial (u:M.Trial n) :=
  if h:M.inside u.1.1 then (D.base u).unmarked.entry h else unusedEntry

theorem LiftData.initial_m : Family D.initial := by
  let W:=M.Trial n × ℝ × Mesh × Mesh
  let f:=fun s:Finset LiftIndex=>fun z:W=>
    if M.inside z.1.1.1 ∧ z.2.2.1.1∈M.cell ∧ z.2.2.2.1∈M.cell then
      ∑ k∈s,D.F z.1 z.2.1 z.2.2.1 z.2.2.2 k else 0
  have a:∀ s,Measurable (f s) := fun s=>Measurable.ite
    ((M.inside_m.preimage measurable_fst.fst.fst).inter
      ((M.cell_m.preimage measurable_snd.snd.fst.fst).inter
        (M.cell_m.preimage measurable_snd.snd.snd.fst)))
    (Finset.measurable_sum s (fun k _=>D.m k)) measurable_const
  refine measurable_of_tendsto_metrizable' (atTop:Filter (Finset LiftIndex)) a
    (tendsto_pi_nhds.mpr fun z=>?_)
  by_cases h:M.inside z.1.1.1
  · simp only [f,and_iff_right h,LiftData.initial,dif_pos h,Widened.entry,periodize]
    by_cases b:z.2.2.1.1∈M.cell ∧ z.2.2.2.1∈M.cell
    · simp only [if_pos b]
      exact ((D.base z.1).unmarked.sum z.2.1 z.2.2.1 z.2.2.2).of_norm.hasSum
    simp only [if_neg b]
    exact tendsto_const_nhds
  simp only [f,h,false_and,if_false,LiftData.initial,dif_neg,not_false_eq_true,unusedEntry]
  exact tendsto_const_nhds

end Model

end UV.OpticalMoment
