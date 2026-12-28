import UV.ZeroBoxProduct
import UV.ZeroBoxTested

/-! Thermodynamic limit after removal of the translation delta. The same finite charged components work at moving nonexceptional momenta and under arbitrary joint Schwartz packet tests. The physical readout depth stays fixed. -/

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
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m)
  {F : Option (Fin n) → ℝ → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ} {f : Option (Fin n) → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ}
  (hc : ∀ c,Vertex H m (chargeRole G L c) (F c) (f c))
  {d : ℕ → ℝ}

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
local notation "Active" => (X × (Fin n → V)) × Chart R

include hv ha hm hc

theorem fixed_graph {b : ℕ → Fin n → V} {t : Fin n → V}
    (h : MeshData G d b t) {x : ℕ → X} {u : X} (hu : Tendsto x atTop (𝓝 u))
    {y : Active → T → V} (hy : Continuous y) {w : Active → ℂ}
    (hw : Regular (transfer G R) w) :
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w F (d i) ((x i,b i),emit (d i) ∘ z) *
        (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w f ((u,t),z) * (direct G g L a (R.flow t z) : ℂ))) :=
  moving_external G R g L hv ha h hu (charged_estimates G L hm (transfer_cont G R) hy hw hc)

theorem packet_graph {J : Type} [Fintype J] (ψ : 𝓢(G.Transfers × (J → V),ℂ))
    (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1) (ht : Tendsto d atTop (𝓝 0))
    {y : G.PacketSpace R J → T → V} (hy : Continuous y)
    {w : G.PacketSpace R J → ℂ} (hw : Regular (readFlow G R) w) :
    Tendsto (fun i => ∫ z,tested G R g L ψ
        (chargedBox (readFlow G R) y w F (d i)) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop
      (𝓝 (∫ z,tested G R g L ψ (charged (readFlow G R) y w f) z (a:=a))) :=
  packet_direct G R g L hv ha ψ hd hs ht
    (charged_estimates G L hm (readFlow_cont G R) hy hw hc)

end UV.BoxLimit