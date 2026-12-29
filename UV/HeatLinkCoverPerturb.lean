import UV.HeatLinkCoverWeights

/-! A direct row and column estimate controls the perturbed massive equation on the infinite cover. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
namespace Kernel
variable (K : Kernel μ)

theorem l2_le {u : Lp ℂ 2 μ} {x : X}
    (h : ∀ᵐ y ∂μ, ‖u y‖ ≤ ‖K.val x y‖) : ‖u‖ ≤ √(K.bound*K.mass) := by
  apply Real.le_sqrt_of_sq_le
  rw [WilsonKernel.l2_norm_square μ u]
  apply (integral_mono_ae ((Lp.memLp u).integrable_norm_pow (p:=2) (by norm_num))
    ((K.rows x).const_mul K.bound) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (K.row_le x) K.nonneg
  filter_upwards [h] with y hy
  rw [pow_two]
  exact mul_le_mul (hy.trans (K.bounded x y)) hy (norm_nonneg _) K.nonneg

theorem row_le_sqrt (x : X) : ‖K.row x‖ ≤ √(K.bound*K.mass) := by
  apply K.l2_le (x:=x)
  filter_upwards [K.row_coe x] with y h
  rw [h,Complex.norm_conj]

variable [SFinite μ] {J P : Kernel μ}

theorem perturbed (p : ∀ x y, P.val x y = J.val x y-K.val x y) :
    P.op = J.op-K.op := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  rw [ContinuousLinearMap.sub_apply]
  filter_upwards [P.op_coe f,K.op_coe f,J.op_coe f,Lp.coeFn_sub (J.op f) (K.op f)]
    with x hp hk hj hs
  have e : P.row x = J.row x-K.row x := by
    apply Lp.ext
    filter_upwards [P.row_coe x,K.row_coe x,J.row_coe x,Lp.coeFn_sub (J.row x) (K.row x)]
      with y a b c d
    rw [a,d,Pi.sub_apply,b,c,p,map_sub]
  rw [hp,hs,Pi.sub_apply,hj,hk,e,inner_sub_left]

theorem small {m v : ℝ} (hm : 0 < m) (hv : m ≤ v) (h : K.Anti)
    (p : ∀ x y, P.val x y = J.val x y-K.val x y) (hp : P.mass ≤ m/2)
    (u : Lp ℂ 2 μ) :
    ‖u‖ ≤ 2 * v⁻¹ * ‖massShift v J.op u‖ := by
  have v0 := hm.trans_le hv
  have k := (le_div_iff₀ v0).mp (mass_lower v0 (K.skew h) u)
  have a : massShift v K.op u = massShift v J.op u - P.op u := by
    rw [K.perturbed p,massShift,massShift,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
    abel
  have t := (P.op.le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (P.op_bound.trans hp) (norm_nonneg _))
  have r := (k.trans (congrArg norm a).le).trans (norm_sub_le _ _)
  rw [mul_assoc,←div_eq_inv_mul,←mul_div_assoc,le_div_iff₀ v0]
  nlinarith [mul_le_mul_of_nonneg_left hv (norm_nonneg u)]

end Kernel

end UV.SlabPhoton.Cover
