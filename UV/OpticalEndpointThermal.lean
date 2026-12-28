import UV.OpticalEndpointModel
import UV.OpticalVolumeFull

/-! One common slab budget pays an unsewn vertex, the square at a Fourier end, and the spatial trace at an independent retained hop. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable {cal : Bool} (M : Model cal)

def loss (r : ℝ) := (M.pulse r)⁻¹^M.E.b
def heat (r : ℝ) (x : Spatial) := exp (-(M.κ/2*M.pulse r^2)*‖x‖^2)
def envelope (r : ℝ) (x : Spatial) := M.loss r*M.heat r x
def symbol (r : ℝ) (x : Spatial) := M.g * ‖x‖^M.E.b * exp (-(M.κ*M.pulse r^2)*‖x‖^2)

theorem pulse_cont : Continuous M.pulse :=
  continuous_abs.rpow_const (p:=M.E.α/2) fun _ => Or.inr (half_pos M.E.ha).le

theorem cost_one {r : ℝ} (h : 0<r) : 1≤M.E.rate r := by
  rw [M.E.rate_formula h]
  exact ((le_add_of_nonneg_right (rpow_nonneg h.le _)).trans
    (le_add_of_nonneg_right (rpow_nonneg h.le _))).trans
    (le_add_of_nonneg_right (rpow_nonneg h.le _))

theorem loss_nn (r : ℝ) : 0≤M.loss r :=
  pow_nonneg (inv_nonneg.mpr (rpow_nonneg (abs_nonneg _) _)) _
theorem heat_one (r : ℝ) (x : Spatial) : M.heat r x≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (half_pos M.hk).le (sq_nonneg _))) (sq_nonneg _))
theorem envelope_nn (r : ℝ) (x : Spatial) : 0≤M.envelope r x :=
  mul_nonneg (M.loss_nn _) (exp_nonneg _)
theorem local_bound (r : ℝ) (x : Spatial) : M.envelope r x≤M.loss r :=
  mul_le_of_le_one_right (M.loss_nn _) (M.heat_one r x)

theorem price_power {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) (n : ℕ)
    (hn : (n:ℝ)*M.E.α/2≤M.E.detPower) :
    (M.pulse r)⁻¹^n≤M.E.rate r := by
  have e : (M.pulse r)⁻¹^n=r^(-((n:ℝ)*M.E.α/2)) := by
    rw [pulse,abs_of_pos hr.1,←rpow_neg hr.1.le,←rpow_mul_natCast hr.1.le]
    congr 1
    ring
  rw [e]
  exact (le_add_of_nonneg_left zero_le_one).trans (M.E.dominates hr.1 hr.2 hn)

theorem loss_le {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : M.loss r≤M.E.rate r :=
  M.price_power hr _ M.E.powers.2.2.2.1

theorem loss_square {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : M.loss r^2≤M.E.rate r := by
  rw [loss,←pow_mul]
  apply M.price_power hr
  unfold Exponents.detPower
  push_cast
  linarith [M.E.ha]

theorem loss_trace {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.loss r*(M.pulse r)⁻¹^3≤M.E.rate r := by
  rw [loss,←pow_add]
  apply M.price_power hr
  push_cast
  rw [add_comm]
  exact M.E.powers.2.2.1

theorem trace_price :
    ∃ C : ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ y : Spatial,
      Summable (fun k=>M.envelope r (M.momentum k+y)) ∧
      (∑' k,M.envelope r (M.momentum k+y)) ≤ C*M.E.rate r := by
  obtain ⟨C,h,b⟩:=ordered_torus_gaussian_shift M.spacings (half_pos M.hk)
  refine ⟨C,h,?_⟩
  intro r hr y
  have u:=M.pulse_pos hr.1
  obtain ⟨s,p⟩:=b (M.pulse r^2) (sq_pos_of_pos u)
    (pow_le_one₀ u.le (M.comparison hr).2.2) y
  rw [sqrt_sq u.le] at p
  refine ⟨s.mul_left _,?_⟩
  unfold envelope
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left p (M.loss_nn r)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.loss_trace hr) h

end Model

end UV.OpticalMoment
