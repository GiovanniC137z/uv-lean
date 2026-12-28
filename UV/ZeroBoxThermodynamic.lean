import UV.ZeroBoxAction
import UV.ZeroBoxOne
import UV.ZeroBoxFourier
import UV.ZeroBoxMatch

/-! The three conclusions of the thermodynamic corollary for the common-source amplitudes. Spatial momenta are sampled, continuous geometric-time momenta are integrated, and the harmonic is absent. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
local notation "Corner" => Option (Fin n)
local notation "End" => E × Bool
local notation "Leg" => (E × Bool) ⊕ T

open scoped SchwartzMap
variable {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  {F : Option (Fin n) → ℝ → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ} {f : Option (Fin n) → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ}
  (hc : ∀ c,Components M (chargeRole G L c) (F c) (f c))
  {d : ℕ → ℝ}


variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
local notation "Active" => (X × (Fin n → V)) × Chart R

include hv ha hc

theorem thermodynamic_fixed {b : ℕ → Fin n → V} {t : Fin n → V}
    (h : MeshData G d b t) {x : ℕ → X} {u : X} (hu : Tendsto x atTop (𝓝 u))
    {y : Active → T → V} (hy : Continuous y) {w : Active → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w F (d i) ((x i,b i),emit (d i) ∘ z) *
        (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w f ((u,t),z) * (direct G g L a (R.flow t z) : ℂ))) :=
  fixed_graph G R L g hv ha M.mass_pos (fun c => Components.toVertex M (hc c)) h hu hy
    (amplitude_regular M g _ hv ha (transfer_cont G R) hw)

theorem thermodynamic_packets {J : Type} [Fintype J] (ψ : 𝓢(G.Transfers × (J → V),ℂ))
    (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1) (ht : Tendsto d atTop (𝓝 0))
    {y : G.PacketSpace R J → T → V} (hy : Continuous y)
    {w : G.PacketSpace R J → ℂ} (hw : Amplitude M g a (readFlow G R) w) :
    Tendsto (fun i => ∫ z,tested G R g L ψ
        (chargedBox (readFlow G R) y w F (d i)) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop
      (𝓝 (∫ z,tested G R g L ψ (charged (readFlow G R) y w f) z (a:=a))) :=
  packet_graph G R L g hv ha M.mass_pos (fun c => Components.toVertex M (hc c)) ψ hd hs ht hy
    (amplitude_regular M g _ hv ha (readFlow_cont G R) hw)

theorem thermodynamic_two_point (h : G.marked=∅) {ρ : ℕ → ℝ} (hp : ∀ i,1≤ρ i)
    (ht : Tendsto ρ atTop atTop)
    {x : ℕ → V} {u : V} (hu : Tendsto x atTop (𝓝 u))
    {y : ((V × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y) {w : ((V × (Fin n → V)) × Chart R) → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    let δ := fun i => reciprocal (ρ i)
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w F (δ i) ((x i,0),emit (δ i) ∘ z) *
        (direct G g L a (R.flow 0 (emit (δ i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (δ i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w f ((u,0),z) * (direct G g L a (R.flow 0 z) : ℂ))) :=
  charged_two_point G R L g hv ha M.mass_pos (fun c => Components.toVertex M (hc c)) h hp ht hu hy
    (amplitude_regular M g _ hv ha (transfer_cont G R) hw)

end UV.BoxLimit