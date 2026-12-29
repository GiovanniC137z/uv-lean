import UV.HeatLinkCoverTilt
import UV.HeatLinkCoverContinuous

/-! A rate fixed by width and the mass floor works before periodization, simultaneously for all real backgrounds and charges. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)
variable (hp : LatticePeriodic b A) (hv : 0<v)

def budget (a : ℝ) := peak a*(4*mass 2)
def rate (a m : ℝ) := min 1 (m/(4*(1+budget a)))
def cost (a m : ℝ) := peak a + 2*m⁻¹*(peak a*budget a)

theorem budget_nn (a : ℝ) : 0 ≤ budget a :=
  mul_nonneg (peak_nonneg _) (mul_nonneg (by norm_num) (mass_nonneg _))

theorem cost_nn (a : ℝ) (hm : 0 < m) : 0 ≤ cost a m := by
  have := peak_nonneg a
  have := budget_nn a
  unfold cost
  positivity

theorem rate_pos (a : ℝ) (hm : 0<m) : 0 < rate a m := by
  have := budget_nn a
  unfold rate
  positivity

theorem rate_le (a m : ℝ) : rate a m ≤ 1 := min_le_left ..

theorem small (a : ℝ) (hm : 0<m) : rate a m * peak a * (4*mass 2) < m/2 := by
  have n := budget_nn a
  have r := rate_pos a hm
  have h := (le_div_iff₀ (show 0<4*(1+budget a) by positivity)).mp
    (show rate a m ≤ m/(4*(1+budget a)) from min_le_right ..)
  rw [mul_assoc,←budget]
  linarith

def R := (hop ha e hA).inv (anti ha e hA hp) hv

def L := (hop ha e hA).rest (anti ha e hA hp) hv

theorem joint (i j : Fin 4) :
    Continuous (fun z : V × V => L ha e hA hp hv (z.1,i) (z.2,j)) :=
  (wilson ha e hA).rest_cont (continuous_link e hA) (anti ha e hA hp) hv i j

theorem entry (hm : 0 < m) (h : m ≤ v) (x y : SpinPoint) :
    ‖L ha e hA hp (hm.trans_le h) x y‖ ≤
      cost a m * v⁻¹^2 * fade (rate a m) (y.1-x.1) := by
  let φ := Profile.cut (rate_pos a hm).le (rate_le a m) x.1 y.1
  have p := Profile.cut_at (rate_pos a hm).le (rate_le a m) x y
  have hc := (φ.moves ha e hA).estimate (P:=(φ.perturb ha e hA).kernel)
    hm h (anti ha e hA hp) (fun _ _ => rfl) (small a hm).le x y p.1
  change ‖φ.weight.val x‖ * ‖L ha e hA hp (hm.trans_le h) x y‖ ≤ cost a m*v⁻¹^2 at hc
  rw [fade,neg_mul,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact (congrArg (fun r => r*‖L ha e hA hp (hm.trans_le h) x y‖) p.2).symm.le.trans hc

end UV.SlabPhoton.Cover
