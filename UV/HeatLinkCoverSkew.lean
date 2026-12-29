import UV.HeatLinkCoverSchur

/-! Absolute Fubini for the two probe factors proves skew adjointness on the full Hilbert space. -/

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

theorem form_int (f g : Lp ℂ 2 μ) :
    Integrable (fun p : X × X => K.val p.1 p.2*g p.2*conj (f p.1)) (μ.prod μ) := by
  apply ((K.bill_int g).add (K.flip.bill_int f).swap).mono'
  · exact ((K.measurable.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        ((Lp.stronglyMeasurable f).measurable.comp measurable_fst))).aestronglyMeasurable
  filter_upwards with p
  rw [norm_mul,norm_mul,Complex.norm_conj]
  change _ ≤ ‖K.val p.1 p.2‖ * ‖g p.2‖^2 + ‖K.val p.1 p.2‖ * ‖f p.1‖^2
  rw [←mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖g p.2‖ - ‖f p.1‖)])
    (norm_nonneg _)

def Anti := ∀ x y, conj (K.val y x) = -K.val x y

theorem skew (h : K.Anti) : K.op.adjoint = -K.op := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.neg_apply,
    inner_neg_left,L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x, ∫ y, K.val x y * g y * conj (f x) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [K.op_integral g] with x hx
      rw [RCLike.inner_apply,hx,integral_mul_const]
    _ = ∫ y, ∫ x, K.val x y * g y * conj (f x) ∂μ ∂μ :=
      integral_integral_swap (K.form_int f g)
    _ = _ := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [K.op_integral f] with y hy
      rw [RCLike.inner_apply,hy,←integral_conj,←integral_const_mul,←integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [map_mul,h x y]; ring

def col (x : X) := -K.row x

omit [SFinite μ] in
theorem col_coe (h : K.Anti) (x : X) :
    (K.col x : X → ℂ) =ᵐ[μ] fun y => K.val y x := by
  filter_upwards [K.row_coe x,Lp.coeFn_neg (K.row x)] with y hy hx
  rw [col,hx,Pi.neg_apply,hy,h y x,neg_neg]

end Kernel

end UV.SlabPhoton.Cover
