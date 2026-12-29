import UV.HeatLinkCoverTransport
import UV.HeatLinkCoverPerturb

/-! The exponential estimate needs a weighted bound on a single resolvent column. The constants here are independent of the multiplier maximum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

namespace Weight
variable [SFinite μ] {w : Weight X} {K J P : Kernel μ} (a : w.Moves K J)
variable {m v : ℝ} (hm : 0 < m) (hv : m ≤ v) (h : K.Anti)
    (p : ∀ x y, P.val x y = J.val x y-K.val x y) (hp : P.mass ≤ m/2)
    (x y : X) (hy : w.val y = 1)
include a hy h

theorem Moves.weighted (hm : 0 < m) (hv : m ≤ v)
    (p : ∀ x y, P.val x y = J.val x y-K.val x y) (hp : P.mass ≤ m/2) :
    ‖w.act (K.inv h (hm.trans_le hv) (K.col y))‖ ≤ 2 * v⁻¹ * √(J.bound * J.mass) := by
  have hn := hm.trans_le hv
  apply (K.small hm hv h p hp _).trans
  rw [a.solve hn h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply J.flip.l2_le (x:=y)
  filter_upwards [w.act_coe (K.col y),K.col_coe h y] with t hs ht
  rw [hs,ht,←a t y,hy,mul_one]
  exact le_rfl

include hm hv p hp in
theorem Moves.estimate :
    ‖w.val x‖ * ‖K.rest h (hm.trans_le hv) x y‖ ≤
      (J.bound+2*m⁻¹*(J.bound*J.mass))*v⁻¹^2 := by
  have hn := hm.trans_le hv
  let u := w.act (K.inv h hn (K.col y))
  have hc := sqrt_nonneg (J.bound*J.mass)
  have hu : ‖u‖ ≤ 2 * m⁻¹ * √(J.bound * J.mass) :=
    (a.weighted h y hy hm hv p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ hm hv) (by norm_num)) hc)
  have hr := (norm_inner_le_norm (𝕜:=ℂ) (J.row x) u).trans (mul_le_mul
    (J.row_le_sqrt x) hu (norm_nonneg _) hc)
  rw [mul_left_comm,←pow_two,sq_sqrt (mul_nonneg J.nonneg J.mass_nn)] at hr
  rw [←norm_mul,a.solve_pair hn h,hy,mul_one,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),mul_comm _ (v⁻¹^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add (J.bounded x y) hr

end Weight

end UV.SlabPhoton.Cover
