import UV.ZeroKuboLink
import UV.ZeroKuboPhaseSum

/-! At a fixed root the same periodic twist acts on every winding. The Wilson increment has opposite signs in the two physical backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {b : Frame} {F G H B : Connection b}
def angle (e s : ℝ) := ((e*s:ℝ):ℂ)*Complex.I

theorem line_int (F : Connection b) (x z : V) :
    IntervalIntegrable (fun t => ⟪z,F.A (x+t • z)⟫) volume 0 1 := by
  have h := F.ha
  exact (show Continuous (fun t : ℝ => ⟪z,F.A (x+t • z)⟫) by fun_prop).intervalIntegrable _ _

theorem line_plus (hp : ∀ p,G.A p=F.A p+B.A p) (x z : V) :
    line G.A x z = line F.A x z + line B.A x z := by
  simp only [line,hp,inner_add_right]
  exact intervalIntegral.integral_add (line_int F x z) (line_int B x z)

theorem line_minus (hm : ∀ p,H.A p=F.A p-B.A p) (x z : V) :
    line H.A x z = line F.A x z - line B.A x z := by
  simp only [line,hm,inner_sub_right]
  exact intervalIntegral.integral_sub (line_int F x z) (line_int B x z)

def pivot (R e : ℝ) (B : V → V) (o x y : V) := angle e (anchor R B o x y)

theorem entry_plus (hp : ∀ p,G.A p=F.A p+B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (e*link R B.A o x u z y)*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (pivot R e B.A o x y-pivot R e B.A o u y) *
        liftedEntry a e G.A (x+y) z i j := by
  change Complex.exp (angle e (link R B.A o x u z y)) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line G.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_plus hp]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem entry_minus (hm : ∀ p,H.A p=F.A p-B.A p) (R a e : ℝ)
    (o x u z y : V) (i j : Fin 4) :
    unit (-(e*link R B.A o x u z y))*liftedEntry a e F.A (x+y) z i j =
      Complex.exp (-pivot R e B.A o x y - -pivot R e B.A o u y) *
        liftedEntry a e H.A (x+y) z i j := by
  change Complex.exp (((-(e*link R B.A o x u z y):ℝ):ℂ)*Complex.I) *
    (Complex.exp (angle e (line F.A (x+y) z))*_) =
    _ * (Complex.exp (angle e (line H.A (x+y) z))*_)
  rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add,line_minus hm]
  congr 2
  simp only [pivot,angle,link,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end UV.SlabPhoton.Periodic
