import UV.HeatLinkCoverAction

/-! An L² resolvent column has a canonical representative. It solves the remainder equation at every endpoint, even on the diagonal. -/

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
variable [SFinite μ]
variable (h : K.Anti) {v : ℝ} (hv : 0 < v)

theorem column_ae (y : X) : (fun x => K.rest h hv x y) =ᵐ[μ]
    fun x => -(v⁻¹:ℝ) • K.inv h hv (K.col y) x := by
  let u := K.inv h hv (K.col y)
  have a : (v:ℂ) • u + K.op u = K.col y := K.inv_right h hv _
  filter_upwards [K.op_coe u,K.col_coe h y,Lp.coeFn_add ((v:ℂ) • u) (K.op u),
    Lp.coeFn_smul (v:ℂ) u] with x hx hy hu hv'
  rw [a,hy,Pi.add_apply,hv',Pi.smul_apply,smul_eq_mul,hx] at hu
  change K.val x y = (v:ℂ)*u x + K.sandwich h hv x y at hu
  change K.rest h hv x y = -(v⁻¹:ℝ) • u x
  rw [rest,hu,Complex.real_smul]
  push_cast
  have vn : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

theorem composition (x y : X) :
    (∫ z,K.val x z * K.rest h hv z y ∂μ) =
      -((v⁻¹:ℝ):ℂ) * K.sandwich h hv x y := by
  rw [sandwich,row_eval,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [K.column_ae h hv y] with z hz
  rw [hz,Complex.real_smul,Complex.ofReal_neg,mul_left_comm]

theorem pointwise (x y : X) :
    (v:ℂ) * K.rest h hv x y + ((v⁻¹:ℝ):ℂ) * K.val x y +
      (∫ z,K.val x z * K.rest h hv z y ∂μ) = 0 := by
  rw [K.composition h hv,rest]
  push_cast
  have vn : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

end Kernel

end UV.SlabPhoton.Cover
