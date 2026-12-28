import UV.OpticalEndpointSingletMeeting
import UV.OpticalEndpointSectors
import UV.OpticalEndpointPhysical
import UV.OpticalEndpointSpinMask
import UV.OpticalEndpointPinned
import UV.OpticalEndpointPacket

/-! Generate visited charged words. The first spatial sum is paid either by a retained hop or by a pair of external profiles. Additional visits and the inverse segments share the very same spatial variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {n : ℕ} {l r : List (Fin n)} {a : Bool} {ν : Measure Y} [SFinite ν]

inductive Route (X : Type) [MeasurableSpace X] (n : ℕ) :
    Bool→List (Fin n)→List (Fin n)→{Y : Type}→ [MeasurableSpace Y]→(ν : Measure Y)→
      [SFinite ν]→(M.Point X Y n→ℂ)→Prop where
  | visit (H : Option (M.Vertex X n)) (A B : Bundle n) :
      Route X n false A.ids B.ids M.slab (M.unsplit H A B)
  | neutral {V : ℝ→ℂ} (m : Measurable V) {C : ℝ} (hC : 0≤C)
      (cost : ∀ r∈Ioc (0:ℝ) 1,‖V r‖≤C*M.E.rate r) (A B : Bundle n) :
      Route X n false A.ids B.ids M.slab (M.meeting V A B)
  | retained (H : M.Vertex X n) (A B : Bundle n) :
      Route X n true A.ids B.ids M.slab (M.unsplit (some H) A B)
  | endpoint {τ : M.Path × X→ℝ} (h : Measurable τ) (A B : Bundle n) :
      Route X n false A.ids B.ids (Measure.dirac ()) (M.pinned τ A B)
  | tested (v w : Profile) (u b : M.Translation X n) :
      Route X n true [] [] (Measure.dirac ()) (M.packets v w u b)
  | segment {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {a l r F}
      (f : Route X n a l r ν F) (H : M.Mask (fun q : M.Point X Y n=>q.1.1)) :
      Route X n a l r ν (fun q=>F q*H.value q)
  | append {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {a l r u v F G}
      (f : Route X n a l r ν F) (g : Route X n false u v ρ G) :
      Route X n a (l++u) (r++v) (ν.prod ρ)
        (fun q : M.Point X (Y×Z) n=>F (q.1,q.2.1.1,q.2.2)*G (q.1,q.2.1.2,q.2.2))

theorem route_rule {F : M.Point X Y n→ℂ} (h : M.Route X n a l r ν F) :
    M.Block a l r ν F := by
  induction h with
  | visit H A B => exact M.ordinary H A B
  | neutral m hC cost A B => exact M.meeting_rule m hC cost A B
  | retained H A B => exact M.anchor H A B
  | endpoint h A B => exact M.endpoints h A B
  | tested v w u b => exact M.elementary v w u b
  | segment _ H ih => exact ih.attach H
  | append _ _ ih ik => exact ih.join ik

end Model

end UV.OpticalMoment
