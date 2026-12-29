import UV.OpticalEndpointInfiniteSchwartz

/-! The two external conventions. Each plan integrates its own independent spatial variables and records the joint external packet only once. -/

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
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}

open scoped SchwartzMap
variable (G : CTPacketGraph E n) [Fintype E]

structure Plan where
  Z : Type
  [m : MeasurableSpace Z]
  μ : Measure Z
  [sf : SFinite μ]
  k : Z→E→Spatial
  k_m : ∀ i,Measurable (fun z=>k z i)
  packet : Z→ℂ
  packet_m : Measurable packet
  pay : ∀ h : ℝ,0<h→Integrable (fun z=>‖packet z‖ * ∏ i,line G h i (k z i)) μ

attribute [instance] Plan.m Plan.sf

variable [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

def fixedPlan {b : Fin n→Spatial} (hb : regular G b) : Plan G where
  Z := SpatialChart R
  μ := volume
  k := flow R b
  k_m := flow_fixed_m R b
  packet _ := 1
  packet_m := measurable_const
  pay h hh := by
    simp only [norm_one,one_mul]
    exact fixed_integrable G R hh hb

def packetPlan {J : Type} [Fintype J] {a : (J→Spatial)→Out G} (ha : Measurable a)
    (ψ : 𝓢(Out G × (J→Spatial),ℂ)) : Plan G where
  Z := PacketSpace G R J
  μ := volume
  sf := by
    change SFinite ((volume : Measure (J→Spatial)).prod
      ((volume : Measure (Out G)).prod (volume : Measure (SpatialChart R))))
    letI : SFinite ((volume : Measure (Out G)).prod (volume : Measure (SpatialChart R))) :=
      Measure.prod.instSFinite
    exact Measure.prod.instSFinite
  k z := openFlow G R (shear G R a z).2
  k_m i := (open_flow_m G R i).comp (measurable_snd.comp (shear_preserving G R ha).measurable)
  packet z := ψ (z.2.1,z.1)
  packet_m := ψ.continuous.measurable.comp (measurable_snd.fst.prodMk measurable_fst)
  pay _ hh := schwartz_integrable G R hh ha ψ

end ContinuousLoop

end UV.OpticalMoment
