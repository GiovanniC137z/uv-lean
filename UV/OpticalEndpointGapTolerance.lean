import UV.OpticalEndpointPower
import UV.OpticalEndpointGapSpend

/-! Any positive centrifugal gap pays for an arbitrary real determinant exponent and any exponential price on the inverse three-halves power of the minimum. There is also room for a polynomial of arbitrary degree. -/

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

def ledger (A D ε : ℝ) (p:M.Path) :=
  A*M.B p + D*peak p^(3/2:ℝ) - ε*M.clock p M.T

theorem ledger_m (A D ε : ℝ) : Measurable (M.ledger A D ε) :=
  ((measurable_const.mul M.moving_B_m).add (measurable_const.mul
    (peak_m.pow_const (3/2:ℝ)))).sub (measurable_const.mul M.clock_end_m)

theorem size_moving_m : Measurable M.size :=
  (measurable_const.add M.moving_B_m).add (peak_m.pow_const (2:ℕ))

theorem slack {ε:ℝ} (he:0<ε) :
    ∃ d:ℝ,0<d ∧ ∀ A D:ℝ,
     Integrable (fun p=>exp (M.ledger A D ε p+d*M.size p)) M.law := by
  obtain ⟨a,ha,i⟩:=rough_gaussian M.ht
  have w:=M.tipScale_pos
  let q:=min a (ε/2*M.tipScale)
  have hq:0<q:=lt_min ha (by positivity)
  let d:=q/2
  have hd:0<d:=half_pos hq
  refine ⟨d,hd,fun A D=>?_⟩
  let C:=d+M.T*(4*|A+d|^2/(ε/2))+|D| * (|D|/d)^3
  refine (i.const_mul (exp C)).mono'
    (((M.ledger_m A D ε).add (measurable_const.mul M.size_moving_m)).exp.aestronglyMeasurable) ?_
  filter_upwards [M.good,Gap.finite_ae M.ht] with p hp h
  rw [Real.norm_of_nonneg (exp_nonneg _),←exp_add,exp_le_exp]
  have b:=M.clock_spend (A+d) (half_pos he) p hp
  have u:=absorb_loop D hd (peak_pos M.ht p).le
  have e:=mul_le_mul_of_nonneg_left (M.tip_estimate p h hp) hq.le
  have x:=mul_le_mul_of_nonneg_right (show q≤a from min_le_left _ _) (sq_nonneg (rough p))
  have y:=mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ w).mpr
    (show q≤ε/2*M.tipScale from min_le_right _ _)) (M.clock_pos p)
  change M.ledger A D ε p+d*(1+M.B p+peak p^2)≤C+a*rough p^2
  unfold C ledger
  have z:2*d=q:=by unfold d;ring
  rw [←z] at e x y
  linarith only [b,u,e,x,y]

theorem all_degrees {ε:ℝ} (he:0<ε) (A D:ℝ) (n:ℕ) :
    Integrable (fun p=>M.size p^n*exp (M.ledger A D ε p)) M.law := by
  obtain ⟨d,h,i⟩:=M.slack he
  refine ((i A D).const_mul ((n.factorial:ℝ)/d^n)).mono'
    (((M.size_moving_m.pow_const n).mul (M.ledger_m A D ε).exp).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (M.size_nn p) _) (exp_nonneg _)),exp_add,
    mul_comm (exp (M.ledger A D ε p)),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_power n h (M.size_nn p)) (exp_nonneg _)

def control (A D ε:ℝ) (n:ℕ) (p:M.Path) := M.size p^n*exp (M.ledger A D ε p)

theorem control_nn (A D ε:ℝ) (n:ℕ) (p:M.Path) : 0≤M.control A D ε n p :=
  mul_nonneg (pow_nonneg (M.size_nn p) _) (exp_nonneg _)

theorem control_two {ε:ℝ} (he:0<ε) (A D:ℝ) (n:ℕ) : MemLp (M.control A D ε n) 2 M.law := by
  apply (memLp_two_iff_integrable_sq (M.all_degrees he A D n).aestronglyMeasurable).mpr
  apply (M.all_degrees (show 0<2*ε by positivity) (2*A) (2*D) (n*2)).congr
  filter_upwards with p
  rw [pow_mul,mul_pow,←exp_nat_mul]
  congr 2
  unfold ledger
  push_cast
  ring

end Model

end UV.OpticalMoment
