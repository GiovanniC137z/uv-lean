import UV.OpticalEndpointInfinitePins

/-! Induction on charged propagation with one retained anchor for an integrated spatial carrier. Hopping and angle order constraints are measurable multipliers. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {Y : Type} [MeasurableSpace Y]
  {l r : List (Fin n)} {a : Bool} {ν : Measure Y} [SFinite ν]

inductive Route :
    Bool→List (Fin n)→List (Fin n)→{Y : Type}→ [MeasurableSpace Y]→(ν : Measure Y)→
      [SFinite ν]→(K.Point Y→ℂ)→Prop where
  | visit (H : Option (K.Vertex)) (A B : List (Fin n)) :
      Route false A B K.M.slab (K.unsplit H A B)

  | retained (H : K.Vertex) (A B : List (Fin n)) :
      Route true A B K.M.slab (K.unsplit (some H) A B)
  | endpoint {τ : K.Path × X→ℝ} (h : Measurable τ) (A B : List (Fin n)) :
      Route false A B (Measure.dirac ()) (K.pinned τ A B)

  | segment {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {a l r F}
      (f : Route a l r ν F) (H : K.cost.Mask (fun q : K.Point Y=>q.1.1)) :
      Route a l r ν (fun q=>F q*H.value q)
  | append {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {a l r u v F G}
      (f : Route a l r ν F) (g : Route false u v ρ G) :
      Route a (l++u) (r++v) (ν.prod ρ)
        (fun q : K.Point (Y×Z)=>F (q.1,q.2.1.1,q.2.2)*G (q.1,q.2.1.2,q.2.2))

theorem route_rule {F : K.Point Y→ℂ} (h : K.Route a l r ν F) :
    K.Block a l r ν F := by
  induction h with
  | visit H A B => exact K.ordinary H A B

  | retained H A B => exact K.anchor H A B
  | endpoint h A B => exact K.endpoints h A B

  | segment _ H ih => exact ih.attach H
  | append _ _ ih ik => exact ih.join ik

end Fiber

end ContinuousLoop

end UV.OpticalMoment
