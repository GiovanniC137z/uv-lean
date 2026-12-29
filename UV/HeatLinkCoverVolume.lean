import UV.HeatLinkCoverKernel
import UV.ZeroKuboLocal

/-! Full four-spin space on the cover, with counting measure on spin and Lebesgue measure on the locked plane coordinates. -/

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

theorem radial {s : ℝ} (hs : 0 < s) (z : V) :
    Integrable (fun y : SpinPoint => fade s (y.1-z)) μ₀ ∧
    (∫ y : SpinPoint, fade s (y.1-z) ∂μ₀) = 4 * mass s := by
  have i : Integrable (fun y : SpinPoint => fade s (y.1-z)) μ₀ :=
    ((fade_int hs).comp_sub_right z).comp_fst _
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  simp_rw [integral_count]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_const_mul,integral_sub_right_eq_self,mass]
  norm_num

theorem radial_le {C s : ℝ} (hs : 0 < s) {g : SpinPoint → ℂ} (hg : Measurable g) (z : V)
    (h : ∀ y, ‖g y‖ ≤ C * fade s (y.1-z)) :
    Integrable (fun y => ‖g y‖) μ₀ ∧ (∫ y,‖g y‖ ∂μ₀) ≤ C * (4 * mass s) := by
  have i := (radial hs z).1.const_mul C
  have r : Integrable (fun y => ‖g y‖) μ₀ :=
    i.mono' hg.norm.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h y)
  exact ⟨r,(integral_mono r i h).trans_eq (by rw [integral_const_mul,(radial hs z).2])⟩

structure Radial (C s : ℝ) where
  nn : 0 ≤ C
  pos : 0 < s
  val : SpinPoint → SpinPoint → ℂ
  measurable : Measurable (Function.uncurry val)
  cost : ∀ x y, ‖val x y‖ ≤ C*fade s (y.1-x.1)

namespace Radial
variable {C s : ℝ} (G : Radial C s)

theorem row (x : SpinPoint) :
    Integrable (fun y => ‖G.val x y‖) μ₀ ∧ (∫ y,‖G.val x y‖ ∂μ₀) ≤ C * (4 * mass s) :=
  radial_le G.pos (G.measurable.comp (measurable_const.prodMk measurable_id)) x.1 (G.cost x)

theorem col (y : SpinPoint) :
    Integrable (fun x => ‖G.val x y‖) μ₀ ∧ (∫ x,‖G.val x y‖ ∂μ₀) ≤ C * (4 * mass s) :=
  radial_le G.pos (G.measurable.comp (measurable_id.prodMk measurable_const)) y.1
    (fun x => (G.cost x y).trans_eq (by rw [fade,fade,norm_sub_rev]))

def kernel : Kernel μ₀ where
  val := G.val
  measurable := G.measurable
  bound := C
  nonneg := G.nn
  bounded x y := (G.cost x y).trans (mul_le_of_le_one_right G.nn
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr G.pos.le) (norm_nonneg _))))
  mass := C*(4*mass s)
  mass_nn := mul_nonneg G.nn (mul_nonneg (by norm_num) (mass_nonneg s))
  rows x := (G.row x).1
  cols y := (G.col y).1
  row_le x := (G.row x).2
  col_le y := (G.col y).2

end Radial

end UV.SlabPhoton.Cover
