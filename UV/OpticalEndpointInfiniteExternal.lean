import UV.OpticalEndpointInfiniteJoint
import UV.OpticalEndpointInfiniteConservation
import UV.OpticalEndpointInfiniteContact
import UV.OpticalEndpointInfiniteRestored
import UV.OpticalEndpointInfiniteRootedVisits

/-! The external choices in the continuum theorem. Ground the connected component at a marked vertex if one is present. The packet allows arbitrary measurable auxiliary contributions to net transfers. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink
open scoped SchwartzMap

variable {n m : ℕ} (G : CTPacketGraph (Fin n) m)

inductive External
  | fixed (R : WilsonIncidenceBasis G.Row) (b : Fin m→Spatial) (hb : regular G b)
  | smeared (R : WilsonIncidenceBasis G.Row) (J : Type) [Fintype J]
      (a : (J→Spatial)→Out G) (ha : Measurable a) (ψ : 𝓢(Out G × (J→Spatial),ℂ))

variable {G}

def External.plan (e : External G) : Plan G := by
  cases e with
  | fixed R b hb => exact fixedPlan G R hb
  | smeared R J a ha ψ => exact packetPlan G R ha ψ

theorem packet_law {J : Type} [Fintype J] (R : WilsonIncidenceBasis G.Row)
    {a : (J→Spatial)→Out G} (ha : Measurable a) (ψ : 𝓢(Out G × (J→Spatial),ℂ))
    (z : PacketSpace G R J) :
    (packetPlan G R ha ψ).k z=openFlow G R (shear G R a z).2 ∧
    (packetPlan G R ha ψ).packet z=ψ (z.2.1,z.1) := ⟨rfl,rfl⟩

theorem single_root (b : Fin m→Spatial) (h : ∀ j,b j=0) (e : G.marked=∅) :
    regular G b := by
  refine ⟨fun j _=>h j,?_⟩
  simp [e]

end ContinuousLoop

end UV.OpticalMoment
