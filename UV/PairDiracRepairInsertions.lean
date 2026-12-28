import UV.PairDiracRepairSeparation
import UV.PairDiracRepairLattice

/-! Actual Fourier multipliers at a marked vertex. The two factors of the kinetic square see a common intermediate momentum. The complex coefficients of the Taylor expansion stay outside these multipliers. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {n m : ℕ}

structure Route (X : Type) [MeasurableSpace X] where
  offset : X → K
  meas : Measurable offset

variable (M : Model) (a : ℝ) (b : Route X)

def rootAt (l : Chord X n) (x : X) (k : K) :=
  lmark M.m M.τ (axis l x) (k + (b.offset x + shift l x))

def stepRoute (l : Chord X n) : Route X :=
  ⟨fun x => b.offset x + transfer l x,b.meas.add (transfer_meas _)⟩

def paired (l : Chord X n) (x : X) (j : Site) :=
  hopMark M.g M.τ (axis l x) (b.offset x + shift l x) M.δ j

def offVertex (l : Chord X n) (x : X) (j : Site) (t : ℝ) :=
  phases a l x t • alpha (paired M b l x j)

def squareSpin (l : Chord X n) (d : Chord X m) (x : X) (j : Site) :=
  let k := orderedTorusMomentum M.δ j
  (((rootAt M b l x k * rootAt M (stepRoute b l) d x k : ℝ):ℂ) • beta)

def onVertex (l : Chord X n) (d : Chord X m) (x : X) (j : Site) (t : ℝ) :=
  (phases a l x t * phases a d x t) • squareSpin M b l d x j

theorem root_meas (l : Chord X n) (k : K) :
    Measurable (fun x => rootAt M b l x k) :=
  point_meas (repair_kinetic_root_contDiff M.hm M.ht) l
    (measurable_const.add (b.meas.add (shift_meas l)))

theorem paired_meas (l : Chord X n) (j : Site) :
    Measurable (fun x => paired M b l x j) :=
  point_meas (vhop_smooth M.g M.τ) l
    (measurable_const.add (b.meas.add (shift_meas l)))

theorem off_meas (l : Chord X n) (j : Site) :
    Measurable (fun z : X × ℝ => offVertex M a b l z.1 j z.2) :=
  (phase_meas a l).smul
    (alpha_cont.measurable.comp ((paired_meas M b l j).comp measurable_fst))

theorem on_meas (l : Chord X n) (d : Chord X m) (j : Site) :
    Measurable (fun z : X × ℝ => onVertex M a b l d z.1 j z.2) := by
  let k := orderedTorusMomentum M.δ j
  have h := (root_meas M b l k).mul (root_meas M (stepRoute b l) d k)
  exact ((phase_meas a l).mul (phase_meas a d)).smul
    ((Complex.continuous_ofReal.measurable.comp (h.comp measurable_fst)).smul measurable_const)

theorem off_slot (l : Chord X n) (x : X) (j : Site) (T t s : ℝ) (p : Fibre) :
    Matrix.trace (green (empty p) T t s * offVertex M a b l x j s) = 0 := by
  rw [offVertex,mul_smul_comm,Matrix.trace_smul,mixed_zero,smul_zero]

end UV.FixedShell
