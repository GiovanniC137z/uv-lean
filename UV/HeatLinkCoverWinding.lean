import UV.HeatLinkCoverGauge
import UV.HeatLinkCoverResolvent

/-! Pointwise winding identity of the continuous remainders. The subtracted direction is frozen at the base point before the cover inverse is taken. -/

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
open UV.RelativeSoft.Chord UV.HeatBulk.Variation
variable (F B : Connection b) (t : ℝ) (hv : 0<v)

def field (F : Connection b) := block ha e F.ha F.periodic hv

theorem constant_shift (c x y : V) :
    field ha e hv (shift F B t) x y =
      unit (e*t*inner ℝ (y-x) c) •
        field ha e hv (shift F (residual B c) t) x y := by
  let U := shift F B t
  let U' := shift F (residual B c) t
  ext i j
  have p := (gauge ha e F B t c).remainder hv
    (anti ha e U.ha U.periodic) (anti ha e U'.ha U'.periodic) (x,i) (y,j)
  have u : unit (e*t*inner ℝ x c) ≠ 0 := Complex.exp_ne_zero _
  rw [Matrix.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ u
  rw [←mul_assoc,←unit_add,inner_sub_left,show e*t*inner ℝ x c +
      e*t*(inner ℝ y c - inner ℝ x c) = e*t*inner ℝ y c by ring]
  exact p

theorem winding (x : V) (w : Net b) :
    field ha e hv (shift F B t) x (x+(w:V)) =
      unit (e*t*inner ℝ (w:V) (B.A x)) •
        field ha e hv (shift F (residual B (B.A x)) t) x (x+(w:V)) := by
  simpa only [add_sub_cancel_left] using
    constant_shift ha e F B t hv (B.A x) x (x+(w:V))

theorem diagonal (x : V) :
    field ha e hv (shift F B t) x x =
      field ha e hv (shift F (residual B (B.A x)) t) x x := by
  simpa only [sub_self,inner_zero_left,mul_zero,unit,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_smul] using constant_shift ha e F B t hv (B.A x) x x

end UV.SlabPhoton.Cover
