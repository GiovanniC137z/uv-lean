import UV.OpticalEndpointBundleImages
import UV.OpticalEndpointArbitraryPhysical
import UV.OpticalEndpointBundleMass

/-! Spatial operators on the fundamental cube. All bundle transition functions and all powers of the Wilson chord are still inside the lift sum. -/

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

abbrev SpinLift:=ℝ→Mesh→Mesh→LiftIndex→ℂ
def lift_meas (F:SpinLift):=∀ k, Measurable (fun z:ℝ × Mesh × Mesh=>F z.1 z.2.1 z.2.2 k)
def periodize (F:SpinLift) (t:ℝ) (x y:Mesh):=
  if x.1∈M.cell ∧ y.1∈M.cell then ∑' k,F t x y k else 0

structure Widened (p:M.Path) (a:ℝ) (F:SpinLift) : Prop where
  nn:0≤a
  m:lift_meas F
  bound:∀ t x y k, ‖F t x y k‖≤a*M.spreadRate (p.val (M.clip t))*
    M.liftedDensity (4*M.lapseAt p t) x.1 y.1 k

namespace Widened
variable {M} {p:M.Path} {a:ℝ} {F:SpinLift} (q:M.Widened p a F)
include q

theorem sum (t:ℝ) (x y:Mesh) : Summable (fun k=>‖F t x y k‖) :=
  ((M.lifted_sum (mul_pos (by norm_num) (M.lapseAt_pos p t)) x.1 y.1).mul_left
    (a*M.spreadRate (p.val (M.clip t)))).of_nonneg_of_le (fun _=>norm_nonneg _) (q.bound t x y)

theorem period_m :
    Measurable (fun z:ℝ × Mesh × Mesh=>M.periodize F z.1 z.2.1 z.2.2) := by
  refine Measurable.ite ((M.cell_m.preimage measurable_snd.fst.fst).inter
    (M.cell_m.preimage measurable_snd.snd.fst)) ?_ measurable_const
  exact measurable_of_tendsto_metrizable' (atTop:Filter (Finset LiftIndex))
    (fun s=>Finset.measurable_sum s (fun k _=>q.m k))
    (tendsto_pi_nhds.mpr (fun z=>(q.sum z.1 z.2.1 z.2.2).of_norm.hasSum))

theorem price (t:ℝ) (x y:Mesh) :
    ‖M.periodize F t x y‖≤a*M.spreadRate (p.val (M.clip t))*M.images (4*M.lapseAt p t) x.1 y.1 := by
  unfold periodize
  split
  · change _≤_*(∑' k,M.liftedDensity _ x.1 y.1 k)
    rw [←tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (q.sum t x y)).trans
      ((q.sum t x y).tsum_le_tsum (q.bound t x y)
        ((M.lifted_sum (mul_pos (by norm_num) (M.lapseAt_pos p t)) x.1 y.1).mul_left _))
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg q.nn (M.spreadRate_nn _)) (twoBand_heat_envelope_nonneg ..)
end Widened

end Model

end UV.OpticalMoment
