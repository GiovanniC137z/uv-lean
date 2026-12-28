import UV.OpticalEndpointInfiniteMargin
import UV.OpticalEndpointRates

/-! Borrow a positive fraction of the strict Hardy margin for every incidence at a visit. Both split halves and the translated Gaussian fit the same enlarged radial cost. -/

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


open ContinuousLoop

def sliceLoss (n : ℕ) (r : ℝ) := (r^(M.slice n))⁻¹^(2*n)
def localLoss (n : ℕ) (r : ℝ) := M.sliceLoss n r*M.loss r

theorem extra_mono (n d : ℕ) (hd : d≤2*n) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    (r^(M.slice n))⁻¹^d ≤ M.sliceLoss n r :=
  pow_le_pow_right₀ ((one_le_inv₀ (rpow_pos_of_pos hr.1 _)).mpr
    (rpow_le_one hr.1.le hr.2 (M.slice_pos n).le)) hd

theorem extra_one (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : 1≤M.sliceLoss n r := by
  simpa only [pow_zero] using M.extra_mono n 0 (Nat.zero_le _) hr

theorem local_loss_one (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : 1≤M.localLoss n r :=
  one_le_mul_of_one_le_of_one_le (M.extra_one n hr)
    (one_le_pow₀ ((one_le_inv₀ (M.pulse_pos hr.1)).mpr (M.comparison hr).2.2))

theorem buy_extra (n d j : ℕ) (hd : d≤4*n)
    (hj : (j:ℝ)*M.E.α/2≤M.E.detPower) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    (r^(M.slice n))⁻¹^d*(M.pulse r)⁻¹^j ≤ M.widened.E.rate r := by
  have u : (d:ℝ)*M.slice n+(j:ℝ)*M.E.α/2 ≤ M.widened.E.detPower := by
    rw [M.wider_power,add_comm]
    exact add_le_add hj (M.slices_fit _ _ hd)
  have a := M.widened.E.dominates hr.1 hr.2 u
  refine le_trans (b:=r^(-((d:ℝ)*M.slice n+(j:ℝ)*M.E.α/2))) ?_
    ((le_add_of_nonneg_left zero_le_one).trans a)
  rw [pulse,abs_of_pos hr.1,←rpow_neg hr.1.le,←rpow_neg hr.1.le,←rpow_mul_natCast hr.1.le,
    ←rpow_mul_natCast hr.1.le,←rpow_add hr.1]
  exact le_of_eq (congrArg (fun a : ℝ=>r^a) (by ring))

theorem local_loss_squared (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.localLoss n r^2≤M.widened.E.rate r := by
  rw [localLoss,mul_pow,sliceLoss,loss,←pow_mul,←pow_mul]
  apply M.buy_extra _ _ _ (by omega) _ hr
  unfold Exponents.detPower
  push_cast
  linarith [M.E.ha]

theorem local_loss_rate (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.localLoss n r≤M.widened.E.rate r :=
  (le_self_pow₀ (M.local_loss_one n hr) (by decide : (2:ℕ)≠0)).trans
    (M.local_loss_squared n hr)

theorem continuous_trace_rate (n : ℕ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.localLoss n r*(M.pulse r)⁻¹^3≤M.widened.E.rate r := by
  rw [localLoss,mul_assoc,sliceLoss,loss,←pow_add]
  apply M.buy_extra _ _ _ (by omega) _ hr
  push_cast
  rw [add_comm]
  exact M.E.powers.2.2.1

end Model

end UV.OpticalMoment
