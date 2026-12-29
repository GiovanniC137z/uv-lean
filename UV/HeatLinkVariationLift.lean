import UV.ZeroKuboVariations
import UV.ZeroHeatRestore

/-! A real background phase multiplies each lift before the lattice sum. The Taylor estimate is independent of that phase. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {hr : 0 < R} {b : Frame}


def dilation (F : Connection b) (t : ℝ) : Connection b where
  A x := t • F.A x
  ha := continuous_const.smul F.ha
  M := ‖t‖ * F.M
  hm := mul_nonneg (norm_nonneg _) F.hm
  hb x := (norm_smul t _).trans_le (mul_le_mul_of_nonneg_left (F.hb x) (norm_nonneg _))
  smooth := contDiff_const.smul F.smooth
  periodic w x := by simp only [F.periodic w x]

def shift (F B : Connection b) (t : ℝ) : Connection b where
  A x := F.A x + t • B.A x
  ha := F.ha.add (dilation B t).ha
  M := F.M + (dilation B t).M
  hm := add_nonneg F.hm (dilation B t).hm
  hb x := (norm_add_le _ _).trans (add_le_add (F.hb x) ((dilation B t).hb x))
  smooth := F.smooth.add (dilation B t).smooth
  periodic w x := by simp only [F.periodic w x,B.periodic w x]

variable (F B : Connection b) (e : ℝ)

def term (n : ℕ) (a q : ℝ) (x z : V) (i j : Fin 4) :=
  chordPhase e F.A x z * marked n a q B.A x z i j

theorem term_zero (t : ℝ) (x z : V) (i j : Fin 4) :
    term F B e 0 a (e*t) x z i j = marked 0 a e (shift F B t).A x z i j := by
  have hs : line (shift F B t).A x z = line F.A x z + t * line B.A x z := by
    rw [line_plus (F:=F) (B:=dilation B t) (fun _ => rfl)]
    simp only [dilation,line,real_inner_smul_right,intervalIntegral.integral_const_mul]
  simp only [term,marked,pow_zero,one_mul,liftedEntry]
  change Complex.exp (angle e (line F.A x z)) *
    (Complex.exp (angle (e*t) (line B.A x z))*_) = Complex.exp (angle e (line (shift F B t).A x z))*_
  rw [←mul_assoc,←Complex.exp_add,hs]
  congr 2
  simp only [angle,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem term_error (ha : 0 < a) (n : ℕ) (q h : ℝ) (x z : V) (i j : Fin 4) :
    ‖term F B e n a (q+h) x z i j - term F B e n a q x z i j -
      h • term F B e (n+1) a q x z i j‖ ≤
      (3*‖h‖^2) * (B.M^(n+2) * liftCost a (n+2) * liftSize (2*a) z) := by
  simp only [term,←mul_smul_comm,←mul_sub,norm_mul,chordPhase_norm,one_mul]
  exact mark_error ha B.hm B.hb n q h x z i j


end UV.HeatBulk.Variation
