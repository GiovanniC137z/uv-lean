import UV.HeatLinkCoverCut

/-! Conjugating the unmodified Wilson hop. A single integrable envelope works uniformly in the background, weight range and spin labels. -/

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

namespace Profile
variable (φ : Profile η)

def modulate (x y : SpinPoint) : ℂ := exp (φ.val x.1-φ.val y.1)

theorem measurable : Measurable (Function.uncurry φ.modulate) :=
  Complex.measurable_ofReal.comp ((φ.cont.measurable.comp measurable_fst.fst).sub
    (φ.cont.measurable.comp measurable_snd.fst)).exp

def tilt : Radial (peak a) 2 where
  nn := peak_nonneg _
  pos := by norm_num
  val x y := φ.modulate x y * link a e A x y
  measurable := φ.measurable.mul (wilson ha e hA).measurable
  cost x y := by
    rw [norm_mul,modulate,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul (φ.increase x.1 y.1) ((wilson ha e hA).cost x y)
      (norm_nonneg _) (exp_pos _).le).trans
    rw [mul_left_comm,fade,fade,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (peak_nonneg _)
    apply exp_le_exp.mpr
    linarith [norm_nonneg (y.1-x.1)]

def perturb : Radial (η*peak a) 2 where
  nn := mul_nonneg φ.nn (peak_nonneg _)
  pos := by norm_num
  val x y := φ.modulate x y * link a e A x y - link a e A x y
  measurable := (φ.measurable.mul (wilson ha e hA).measurable).sub (wilson ha e hA).measurable
  cost x y := by
    rw [←sub_one_mul,norm_mul,modulate,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul (φ.loss x.1 y.1) ((wilson ha e hA).cost x y)
      (norm_nonneg _) (mul_nonneg φ.nn (exp_pos _).le)).trans_eq
    rw [mul_mul_mul_comm,fade,fade,←exp_add]
    congr 2
    ring

theorem moves : φ.weight.Moves (hop ha e hA) (φ.tilt ha e hA).kernel := by
  intro x y
  change (↑(exp (φ.val x.1-φ.val y.1)):ℂ) * link a e A x y * ↑(exp (φ.val y.1)) =
    ↑(exp (φ.val x.1)) * link a e A x y
  rw [mul_right_comm,←Complex.ofReal_mul,←exp_add,sub_add_cancel]

end Profile

end UV.SlabPhoton.Cover
