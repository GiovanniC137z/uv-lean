import UV.OpticalEndpointShiftAllCycles

/-! The radial reference carries the full neutral ground exponential and the common centrifugal penalty. The all-cycle estimate contributes only an occupation exponential. -/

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


variable {X:Type} [MeasurableSpace X]

def jointReference (D:BundleGap) (v w:RadialL2) (p:M.Path) :=
  M.external v w 0 p*(M.penalty D p:ℂ)

theorem jointReference_value (D:BundleGap) (v w:RadialL2) (p:M.Path) :
    M.jointReference D v w p =
    conj (read v (p.val 0))*(exp (-(energy*M.T)):ℂ)*read w (p.val M.T)*(M.penalty D p:ℂ) := by
  simp [jointReference,external,angular]

theorem jointReference_m (D:BundleGap) (v w:RadialL2) : Measurable (M.jointReference D v w) :=
  (M.external_m v w 0).mul (Complex.measurable_ofReal.comp
    ((measurable_const.mul M.clock_end_m).neg.exp))

def paidReference (D:BundleGap) (v w:RadialL2) (C:ℝ) (p:M.Path) :=
  M.jointReference D v w p*(exp (C*M.B p):ℂ)

theorem paidReference_m (D:BundleGap) (v w:RadialL2) (C:ℝ) :
    Measurable (M.paidReference D v w C) :=
  (M.jointReference_m D v w).mul (Complex.measurable_ofReal.comp
    ((measurable_const.mul M.moving_B_m).exp))

theorem paidReference_cap (D:BundleGap) (v w:RadialL2) (C:ℝ) (p:M.Path) :
    ‖M.paidReference D v w C p‖≤M.radialMajor (endpoint v) (endpoint w) C 0 (D.lower^2) p := by
  rw [paidReference,jointReference,penalty,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (exp_nonneg _),Real.norm_of_nonneg (exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (M.external_bound v w 0 p) (exp_nonneg _)) (exp_nonneg _)).trans_eq ?_
  change _=ratio v (p.val 0)*ratio w (p.val M.T)*exp (M.ledger C 0 (D.lower^2) p)
  rw [ledger,zero_mul,add_zero,sub_eq_add_neg,exp_add]
  ring

theorem paid_enorm (D:BundleGap) (v w:RadialL2) (C:ℝ)
    (p:M.Path) (z:ℂ) {d:ℕ} (P:Ports d) :
    ‖M.jointReference D v w p*z‖ₑ * ENNReal.ofReal (P.cost M.T) *
      ENNReal.ofReal (exp (C*M.B p)) =
      ‖M.paidReference D v w C p*(z*(P.cost M.T:ℂ))‖ₑ := by
  simp only [paidReference,enorm_mul]
  simp only [←ofReal_norm_eq_enorm,Complex.norm_real,
    Real.norm_of_nonneg (P.cost_nn _),Real.norm_of_nonneg (exp_nonneg _)]
  ac_rfl

end Model

end UV.OpticalMoment
