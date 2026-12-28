import UV.ZeroKuboPacking
import UV.ZeroHeatLift

/-! A Gaussian row and its displacement moments are summable over all winding images. The envelope preserves the physical width in the determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.BoundedHop
variable {b : Frame} {a : ℝ}
def peak (a : ℝ) := exp (25*a^2) / ((4*π*a^2)^2*a^2)
def pixels (a : ℝ) := peak a * ceiling 1

theorem peak_nonneg (a : ℝ) : 0≤peak a := by unfold peak;positivity
theorem pixels_nonneg (a : ℝ) : 0≤pixels a := mul_nonneg (peak_nonneg _) (ceiling_nonneg _)

theorem lift_nn (a : ℝ) (v : V) : 0≤liftSize a v := by
  rw [liftSize,density_eq];positivity

theorem fade_major (ha : 0<a) (v : V) : liftSize a v≤peak a*fade 4 v := by
  let x := ‖v‖
  have h : x + -x^2/(4*a^2) ≤ 25*a^2 + -4*x := by
    field_simp
    nlinarith [sq_nonneg (x-10*a^2)]
  have hh : x * exp (-x^2/(4*a^2)) ≤ exp (25*a^2)*exp (-4*x) := by
    apply (mul_le_mul_of_nonneg_right (show x ≤ exp x by linarith [Real.add_one_le_exp x])
      (exp_pos _).le).trans
    rw [←exp_add,←exp_add]
    exact exp_le_exp.mpr h
  have hc : 0< (4*π*a^2)^2*a^2 := by positivity
  rw [liftSize,density_eq,peak,fade]
  convert div_le_div_of_nonneg_right hh hc.le using 1 <;> dsimp [x] <;> ring

def path (x y : V) (w : Net b) := (w:V)+(y-x)

theorem folded (hb : Spaced b) (ha : 0<a) (x y : V) :
    (∑' w : Net b, liftSize a (path x y w))≤pixels a * exp (-3*sep b x y) := by
  obtain ⟨hi,hv⟩ := packed hb (show (0:ℝ)<1 by norm_num) (y-x)
  let c := peak a*exp (-3*sep b x y)
  have hc : 0≤c := mul_nonneg (peak_nonneg _) (exp_pos _).le
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv hc).trans_eq ?_)
  · rw [←tsum_mul_left]
    refine (lift_sum b ha (y-x)).tsum_le_tsum (fun w => ?_) (hi.mul_left c)
    apply (fade_major ha _).trans
    dsimp only [c]
    rw [mul_assoc,fade,fade,←exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
    unfold path
    linarith [sep_le b x y w]
  unfold pixels c
  ring

theorem folded_moment (hb : Spaced b) (ha : 0<a) (x y : V) (j : ℕ) :
    Summable (fun w : Net b => ‖path x y w‖^j*liftSize a (path x y w)) ∧
    (∑' w : Net b, ‖path x y w‖^j*liftSize a (path x y w))≤liftCost a j*pixels (2*a) := by
  have hh := (lift_sum b (show 0<2*a by positivity) (y-x)).mul_left (liftCost a j)
  have hp := hh.of_nonneg_of_le
    (fun w => mul_nonneg (pow_nonneg (norm_nonneg (path x y w)) j) (lift_nn a (path x y w)))
    (fun w => lift_moment ha j (path x y w))
  refine ⟨hp,(hp.tsum_le_tsum (fun w => lift_moment ha j (path x y w)) hh).trans ?_⟩
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (lift_cost_pos ..)
  exact (folded hb (show 0<2*a by positivity) x y).trans (mul_le_of_le_one_right (pixels_nonneg _)
    (exp_le_one_iff.mpr (by nlinarith [sep_pos b x y])))

end UV.SlabPhoton.Periodic
