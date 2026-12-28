import UV.OpticalEndpointSingletOrders
import UV.OpticalEndpointSingletShift

/-! Specialize the three new incidence rules to the very same optical geometry. No endpoint norm or fourth-order integrability estimate is an input. -/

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
variable (M : Model)
open CircleClock RadialCut UV.FixedShell Clifford
variable {X : Type} [MeasurableSpace X] {n d : ℕ} {μ : ℝ} (h : 0<μ)

theorem optical_contact (w : Bool) (l : ℤ)
    {s : M.constitutive.Base (Aug X) n→Spatial} (hs : Measurable s)
    (D : Chord (M.constitutive.Base (Aug X) n) d) (A B : Mixed n)
    (eq : d=degree (M.constitutive.mixedBundle h A)+degree (M.constitutive.mixedBundle h B))
    (i j : Slot) :
    M.constitutive.Route (Aug X) n true A.ids B.ids M.constitutive.slab
      (fun q=>M.constitutive.shift l (M.constitutive.shared q.1) q.2.1*
        M.constitutive.mixedContact w μ s D A B i j q) :=
  M.constitutive.serve_mixed h w M.mixed_calibration l hs D A B eq i j

theorem optical_quartic (A B : List (Fin n)) (k : A.length+B.length≤4) :
    M.constitutive.Graph X n A B M.constitutive.slab
      (fun q=>M.constitutive.quartic h A B (q.1,q.2,0)) ∧
    ∀ q : M.constitutive.Point X ℝ n,q.2.1∈Icc 0 M.T→
      M.constitutive.quartic h A B q=
        M.constitutive.scalarList μ false A q.1.1 q.2.1 q.1.2.2*
        M.constitutive.scalarList μ true B q.1.1 q.2.1 q.1.2.2 :=
  ⟨M.constitutive.quartic_graph h M.calibrated_powers.1 A B k,M.constitutive.bare_quartic h A B⟩

include h in
theorem optical_external (b : Bool) {f : ℝ→Space} (hf : Continuous f) (i : Fin n) :
    M.constitutive.Graph X n [i] [] M.constitutive.slab (M.constitutive.extScalar μ b f i false) ∧
    M.constitutive.Graph X n [] [i] M.constitutive.slab (M.constitutive.extScalar μ b f i true) :=
  M.constitutive.ext_scalar_graph h b hf i

end Model

end UV.OpticalMoment
