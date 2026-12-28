import UV.ZeroBoxInsertion
import UV.ZeroBoxProbe

/-! Add one photon to every charged line segment. For a spatial photon the second term hits the Wilson contact on that segment, including the mandatory root. The straight-chord position is an independent frozen fraction. The prefix carries the full incoming transfer, the suffix carries none of it. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
local notation "Mat" => Matrix ι ι ℂ

inductive Mark
  | time
  | space (i : Fin 3) (t : ℝ)

def Mark.role : Mark → Role
  | .time => .temporal
  | .space _ _ => .transverse

def pushMode (p : V) (x : RootMomentum) := x + (p 0,point p)

def oneSeat (m r : ℝ) (p : V) (b : Block) (x : RootMomentum) : Mark → Mat
  | .time => H.inverse m r (pushMode p x+b.shift) * blockValue H m r b x
  | .space i t =>
    let G := H.inverse m r (pushMode p x+b.shift)
    let y := x+b.shift
    let a := t • point p
    let d := (H.negativeSymbolDerivative (0,(axis i).val)).eval r (y+(0,a))
    G*d*H.inverse m r y*b.vtx H x.2 + G*b.fresh H (axis i) (x.2+a)

def allSeats (m r : ℝ) (a : Mark) (p : V) : List Block → RootMomentum → Mat
  | [],_ => 0
  | b::l,x => oneSeat H m r p b x a * concatenate H m r l x +
      blockValue H m r b (pushMode p x) * allSeats m r a p l x

theorem all_time (m : ℝ) (p : V) (hp : point p=0) (l : List Block) (x : RootMomentum) :
    allSeats H m r .time p l x = scalarInsert H m r (p 0) l x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [allSeats,scalarInsert,oneSeat,scalarBlock,ih,pushMode,hp,advanceTime]

theorem all_space (m : ℝ) (i : Fin 3) (t : ℝ) (l : List Block) (x : RootMomentum) :
    allSeats H m r (.space i t) 0 l x = vectorInsert H (axis i) m r l x := by
  have hh : pushMode 0 x=x := by
    rw [pushMode,show point 0=0 from map_zero spaceProjection]
    exact add_zero x
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [allSeats,vectorInsert,oneSeat,vectorBlock,ih,hh,
      show point 0=0 from map_zero spaceProjection,smul_zero,
      show ((0,0) : RootMomentum)=0 from rfl,add_zero]

def raised (H : RootedHopping ι) (m r : ℝ) (w : Cycle) (a : Mark) (p : V)
    (x : RootMomentum) := (allSeats H m r a p w.pieces x).trace

inductive Placements (H : RootedHopping ι) (m r : ℝ) (l : Role) :
    (V → RootMomentum → ℂ) → Prop
  | atom (w : Cycle) (a : Mark) (h : a.role=l) : Placements H m r l (raised H m r w a)
  | zero : Placements H m r l (fun _ _ => 0)
  | scale {f} (u : V → ℂ) : Placements H m r l f →
      Placements H m r l (fun p x => u p*f p x)
  | add {f g} : Placements H m r l f → Placements H m r l g →
      Placements H m r l (fun p x => f p x+g p x)

end UV.BoxLimit