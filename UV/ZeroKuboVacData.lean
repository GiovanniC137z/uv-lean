import UV.ZeroKuboVacSpace
import UV.ZeroKuboVacWave
import UV.ZeroKuboVacTotals

/-! Slab inputs and their basepoint estimates. The transverse field is tested on the actual spatial displacement. The scalar variation is integrated along a signed temporal segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal

def vertical (B : TwoBandPoint → ℝ) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :=
  ∫ t in z.1+u..z.1+v,B (t,z.2+y)

theorem vertical_cont {B : TwoBandPoint → ℝ} (hB : Continuous B) (u v : ℝ)
    (y : Spatial) : Continuous (vertical B u v y) := by
  have he (z : TwoBandPoint) : vertical B u v y z =
      (∫ t in u..v,B (z.1+t,z.2+y)) :=
    (intervalIntegral.integral_comp_add_left (fun t => B (t,z.2+y)) z.1).symm
  rw [funext he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry]
  fun_prop

abbrev Form := Spatial →L[ℝ] ℝ
structure Background (R : ℝ) where
  field : TwoBandPoint → Form
  scalarPart : TwoBandPoint → ℝ
  cf : Continuous field
  cs : Continuous scalarPart
  pf : ∀ t x k,field (t,x+wind R k)=field (t,x)
  ps : ∀ t x k,scalarPart (t,x+wind R k)=scalarPart (t,x)

variable {R : ℝ}
def travel (B : Background R) (w y : Spatial) (t : ℝ) (z : TwoBandPoint) :=
  B.field (z.1+t,z.2+y) w - B.field z w

def drift (B : Background R) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :=
  vertical B.scalarPart u v y z - vertical B.scalarPart u v 0 z

theorem drift_cont (B : Background R) (u v : ℝ) (y : Spatial) :
    Continuous (drift B u v y) :=
  (vertical_cont B.cs u v y).sub (vertical_cont B.cs u v 0)

theorem travel_cont (B : Background R) (w y : Spatial) (t : ℝ) :
    Continuous (travel B w y t) := by
  have h := B.cf
  unfold travel
  fun_prop

structure Control (B : Background R) (U : ℝ) : Prop where
  nn : 0≤U
  base : ∀ w, Budget (full R) (fun z => B.field z w) (36*((‖w‖*R)^2*U))
  move : ∀ w y t, Budget (full R) (travel B w y t)
    (360*((‖w‖*(|t|+‖y‖))^2*U))
  time : ∀ u v y, Budget (full R) (drift B u v y) (4*((‖y‖*|v-u|)^2*U))

end UV.SlabPhoton.Vacuum
