import UV.PairDiracRepairAction
import UV.PairDiracRepairEnvelope

/-! Instantiate each factor from the action with either time-side convention. The existence proof chooses only the real bounds. The charged matrix entries are pinned by an equality with the explicit value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Parameters where
  model : Model
  a : ℝ
  T : ℝ
  ha : 0<a
  ht : 0<T

structure Reading (X : Type) [MeasurableSpace X] where
  event : Event X
  active : Bool
  pre : Bool
  translation : Offset X
  left : Slot
  right : Slot

namespace Reading
variable {X : Type} [MeasurableSpace X] (p : Parameters) (d : Reading X)

def source := (d.event.realize p.model p.ht.le p.ha).choose
def budget := (d.event.realize p.model p.ht.le p.ha).choose_spec.choose
def charge (x : X) := d.budget p * d.event.price p.a x

theorem specification :
    (d.source p).val = d.event.value p.model p.a ∧ 0≤d.budget p ∧
    BoundedSite (d.source p) (d.charge p) ∧
    (d.event.hop → SummedSite (d.source p) (d.charge p)) :=
  (d.event.realize p.model p.ht.le p.ha).choose_spec.choose_spec

def segment : Segment X p.T where
  source := d.source p
  site x j := j + d.translation.move x
  site_meas j := measurable_const.add d.translation.meas
  full := d.active
  pre := d.pre
  left := d.left
  right := d.right

theorem entry (x : X) (j : Site) {s t : ℝ} (hs : s∈Icc 0 p.T) (ht : t∈Icc 0 p.T) :
    (chargedEdge p.model (d.segment p) x j).val t s =
      (endpointGreen (select p.model d.active (j + d.translation.move x)) d.pre p.T t s *
        d.event.value p.model p.a x j s) d.left d.right := by
  have h : (t,s) ∈ (Icc 0 p.T ×ˢ Icc 0 p.T) := ⟨ht,hs⟩
  simp only [chargedEdge,if_pos h,raw,siteGreen,segment,(d.specification p).1]

end Reading

end UV.FixedShell
