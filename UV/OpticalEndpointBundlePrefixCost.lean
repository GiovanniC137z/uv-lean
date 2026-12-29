import UV.OpticalEndpointBundleFlatBound

/-! On dyadic prefixes the slab length shrinks, the radial bill cannot increase, and all constants in the spatial estimate stay fixed. -/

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

variable (S:Static)
variable (w:Rotor.Cell)

theorem strip_bill (q:M.History) (n:ℕ) :
    (M.shorter n).B (M.prefixAt q n).1≤M.B q.1 := by
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>
    let H:=M.shorter n
    let p:=(M.prefixAt q n).1
    exact (le_add_of_nonneg_right (H.half.B_nonneg (H.cut true p))).trans
      ((H.B_halves p).le.trans ih)

theorem strip_same (n:ℕ) : (M.shorter n).fieldRate S=M.fieldRate S := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact ((M.shorter n).field_same S).trans ih

theorem strip_cap (q:M.History) (n:ℕ) :
    (M.shorter n).T*((M.shorter n).fieldRate S*(M.shorter n).B (M.prefixAt q n).1)≤
      (M.shorter n).T*(M.fieldRate S*M.B q.1) := by
  rw [M.strip_same]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (M.strip_bill q n) (M.field_nn S))
    (M.shorter n).ht.le

theorem strip_bound (q:M.History) (h:M.inside q.1) (n:ℕ) :
    ‖(M.shorter n).flatDet S (M.prefixAt q n) w‖≤exp (M.T*M.fieldRate S*M.B q.1) := by
  apply ((M.shorter n).flat_bound S w _ (M.prefix_inside q h n)).trans
  rw [exp_le_exp,mul_assoc]
  exact (M.strip_cap S q n).trans (mul_le_mul_of_nonneg_right (M.shorter_le n)
    (mul_nonneg (M.field_nn S) (M.B_nonneg _)))

theorem strip_limit (q:M.History) (h:M.inside q.1) :
    Tendsto (fun n=>(M.shorter n).flatDet S (M.prefixAt q n) w) atTop (𝓝 1) := by
  have b:=(Real.continuous_exp.continuousAt.tendsto.comp
    (M.to_origin.mul_const (M.fieldRate S*M.B q.1))).sub_const 1
  rw [zero_mul,exp_zero,sub_self] at b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun _=>norm_nonneg _) fun n=>?_
  exact ((M.shorter n).flat_defect S w _ (M.prefix_inside q h n)).trans
    (sub_le_sub (exp_le_exp.mpr (M.strip_cap S q n)) le_rfl)

end Model

end UV.OpticalMoment
