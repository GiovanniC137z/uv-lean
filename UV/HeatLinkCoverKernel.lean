import UV.ContinueWilsonKernelOperator
import UV.HeatLinkMassiveInverse

/-! Kernels on an infinite measure space. The row and column budgets give a Schur estimate without an assumption of finite Hilbert–Schmidt norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Kernel {X : Type} [MeasurableSpace X] (μ : Measure X) extends SlabKernel.Bounded X where
  mass : ℝ
  mass_nn : 0 ≤ mass
  rows : ∀ x, Integrable (fun y => ‖val x y‖) μ
  cols : ∀ y, Integrable (fun x => ‖val x y‖) μ
  row_le : ∀ x, (∫ y, ‖val x y‖ ∂μ) ≤ mass
  col_le : ∀ y, (∫ x, ‖val x y‖ ∂μ) ≤ mass

namespace Kernel
variable (K : Kernel μ)

def flip : Kernel μ where
  val x y := K.val y x
  measurable := K.measurable.comp measurable_swap
  bound := K.bound
  nonneg := K.nonneg
  bounded x y := K.bounded y x
  mass := K.mass
  mass_nn := K.mass_nn
  rows := K.cols
  cols := K.rows
  row_le := K.col_le
  col_le := K.row_le

theorem row_mem (x : X) : MemLp (fun y => conj (K.val x y)) 2 μ := by
  have h := K.measurable.comp (measurable_const (a:=x) |>.prodMk measurable_id)
  have r : AEStronglyMeasurable (fun y => conj (K.val x y)) μ :=
    (Complex.continuous_conj.measurable.comp h).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm r).mpr
  apply ((K.rows x).const_mul K.bound).mono' (r.norm.pow 2)
  filter_upwards with y
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),RCLike.norm_conj,pow_two]
  exact mul_le_mul_of_nonneg_right (K.bounded x y) (norm_nonneg _)

def row (x : X) := (K.row_mem x).toLp _

theorem row_coe (x : X) : (K.row x : X → ℂ) =ᵐ[μ] fun y => conj (K.val x y) :=
  (K.row_mem x).coeFn_toLp

theorem row_eval (x : X) (f : Lp ℂ 2 μ) :
    inner ℂ (K.row x) f = ∫ y,K.val x y*f y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.row_coe x] with y hy
  simp [hy,RCLike.inner_apply,mul_comm]

variable [SFinite μ]
def bill (f : Lp ℂ 2 μ) (p : X × X) := ‖K.val p.1 p.2‖ * ‖f p.2‖^2

theorem bill_int (f : Lp ℂ 2 μ) : Integrable (K.bill f) (μ.prod μ) := by
  have h : Measurable (K.bill f) := K.measurable.norm.mul
    (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm.pow_const 2)
  apply (integrable_prod_iff' h.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => (K.cols y).mul_const (‖f y‖^2),?_⟩
  apply (((Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num)).const_mul K.mass).mono'
    h.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  filter_upwards with y
  simp only [bill,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)),integral_mul_const]
  rw [Real.norm_of_nonneg (mul_nonneg (integral_nonneg fun x => norm_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (K.col_le y) (sq_nonneg _)

end Kernel

end UV.SlabPhoton.Cover
