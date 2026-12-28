import UV.OpticalEndpointGapPrefix

/-! Uniform integrable domination of short transfer times in the moving model. Finiteness of the full-clock weight alone would not justify dropping the long tail. -/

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
open Gap

open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

theorem prefix_charge (q:M.History) (n:ℕ) :
    (M.shorter n).B (M.prefixAt q n).1=M.prefixOccupation q.1 n := by
  have e:(M.shorter n).E=M.E:=by
    induction n with
    | zero => rfl
    | succ k ih => exact ih
  unfold B prefixOccupation neutralRadialOccupation
  rw [e]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (M.shorter n).ht.le]
  intro s hs
  have a:=congrArg Prod.fst (M.prefix_values q n hs)
  change (M.prefixAt q n).1.val s=q.1.val s at a
  simp only [a]

theorem gapped_prefix (l:ℤ) (N:ℕ) :
    ∃ K:ℝ,0<K ∧ ∀ q:M.History,M.inside q.1→∀ n:ℕ,
      (M.shorter n).hold (M.prefixAt q n).1 * ‖(M.shorter n).stock l N (M.prefixAt q n)‖≤K := by
  obtain ⟨C,_,b⟩:=M.restricted_stock l N
  refine ⟨exp (M.T*(4*|C|^2/M.barrier.val)),exp_pos _,?_⟩
  intro q h n
  refine (mul_le_mul_of_nonneg_left (b q h n) ((M.shorter n).hold_pos _).le).trans ?_
  rw [hold,←exp_add,exp_le_exp,←M.prefix_charge]
  have a:=(M.shorter n).clock_spend C M.barrier.property (M.prefixAt q n).1 (M.prefix_inside q h n)
  have e:(M.shorter n).strength=M.barrier.val:=M.same_strength n
  rw [e]
  have v:=M.barrier.property
  have w:=mul_le_mul_of_nonneg_right (M.shorter_le n) (by positivity : 0≤4*|C|^2/M.barrier.val)
  linarith only [a,w]

end Model

end UV.OpticalMoment
