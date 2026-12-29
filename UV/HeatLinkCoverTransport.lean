import UV.HeatLinkCoverWeights

/-! Resolvent kernels transform pointwise, including their diagonal remainders. An argument on L² alone would identify them only almost everywhere. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

namespace Weight
variable [SFinite μ] {w : Weight X} {K J : Kernel μ} (a : w.Moves K J)
variable {v : ℝ} (hv : 0 < v) (h : K.Anti) (k : J.Anti)
include a

theorem Moves.inverse (f : Lp ℂ 2 μ) :
    w.act (K.inv h hv f) = J.inv k hv (w.act f) := by
  rw [←J.inv_left k hv (w.act (K.inv h hv f)),a.mass,K.inv_right]

include h k in
omit [SFinite μ] in
theorem Moves.column (y : X) :
    w.act (K.col y) = w.val y • J.col y := by
  apply Lp.ext
  filter_upwards [w.act_coe (K.col y),K.col_coe h y,J.col_coe k y,Lp.coeFn_smul
    (w.val y) (J.col y)] with x ha hb hc hd
  rw [ha,hd,Pi.smul_apply,hb,hc,smul_eq_mul,←a x y,mul_comm]

theorem Moves.pair (x y : X) :
    w.val x * K.sandwich h hv x y = w.val y * J.sandwich k hv x y := by
  rw [Kernel.sandwich,Kernel.sandwich,←a.row x,a.inverse hv h k,a.column h k,
    map_smul,inner_smul_right]

theorem Moves.remainder (x y : X) :
    w.val x * K.rest h hv x y = w.val y * J.rest k hv x y := by
  have r := a.pair hv h k x y
  rw [Kernel.rest,Kernel.rest,mul_left_comm,mul_add,mul_neg,←a x y,r]
  ring

theorem Moves.solve_pair (x y : X) :
    w.val x * K.rest h hv x y =
      ((v⁻¹^2:ℝ):ℂ)*(-J.val x y*w.val y+
        inner ℂ (J.row x) (w.act (K.inv h hv (K.col y)))) := by
  rw [Kernel.rest,a.row x,neg_mul,a x y,Kernel.sandwich]
  ring

end Weight

end UV.SlabPhoton.Cover
