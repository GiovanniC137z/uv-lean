import UV.ZeroBoxDerivedComponent

/-! Thermodynamic limit at fixed nonexceptional transfers, with joint
external packets, and at arbitrary charged two-point momenta. All
three limits start at the concrete Fourier source. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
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
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {d : ℕ → ℝ}


variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
local notation "Active" => (X × (Fin n → V)) × Chart R

local notation "values" => (fun c => CornerData.limitValue M (D c))
local notation "boxes" => (fun c => CornerData.boxValue M (D c))

theorem box_eq {δ : ℝ} (hd : 0<δ) (hs : δ≤1) :
    (fun c => (D c).envelope M δ)=fun c => (D c).boxValue M δ :=
  funext fun c => (D c).on_grid M hd hs

include hv ha

theorem source_fixed {b : ℕ → Fin n → V} {t : Fin n → V}
    (h : MeshData G d b t) {x : ℕ → X} {u : X} (hu : Tendsto x atTop (𝓝 u))
    {y : Active → T → V} (hy : Continuous y) {w : Active → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w boxes (d i) ((x i,b i),emit (d i) ∘ z) *
        (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w values ((u,t),z) * (direct G g L a (R.flow t z) : ℂ))) := by
  refine (thermodynamic_fixed G R L g hv ha M (fun c => (D c).components M) h hu hy hw).congr' ?_
  filter_upwards with i
  simp only [chargedBox,box_eq G L M D (h.positive i) (h.small i)]

theorem source_packets {J : Type} [Fintype J] (ψ : 𝓢(G.Transfers × (J → V),ℂ))
    (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1) (ht : Tendsto d atTop (𝓝 0))
    {y : G.PacketSpace R J → T → V} (hy : Continuous y)
    {w : G.PacketSpace R J → ℂ} (hw : Amplitude M g a (readFlow G R) w) :
    Tendsto (fun i => ∫ z,tested G R g L ψ
        (chargedBox (readFlow G R) y w boxes (d i)) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop
      (𝓝 (∫ z,tested G R g L ψ (charged (readFlow G R) y w values) z (a:=a))) := by
  refine (thermodynamic_packets G R L g hv ha M (fun c => (D c).components M) ψ hd hs ht hy hw).congr' ?_
  filter_upwards with i
  simp only [chargedBox,box_eq G L M D (hd i) (hs i)]

theorem source_two_point (h : G.marked=∅) {ρ : ℕ → ℝ} (hp : ∀ i,1≤ρ i)
    (ht : Tendsto ρ atTop atTop)
    {x : ℕ → V} {u : V} (hu : Tendsto x atTop (𝓝 u))
    {y : ((V × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y) {w : ((V × (Fin n → V)) × Chart R) → ℂ}
    (hw : Amplitude M g a (transfer G R) w) :
    let δ := fun i => reciprocal (ρ i)
    Tendsto (fun i => ∫ z,chargedBox (transfer G R) y w boxes (δ i) ((x i,0),emit (δ i) ∘ z) *
        (direct G g L a (R.flow 0 (emit (δ i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (δ i))) atTop
      (𝓝 (∫ z,charged (transfer G R) y w values ((u,0),z) * (direct G g L a (R.flow 0 z) : ℂ))) := by
  intro δ
  refine (thermodynamic_two_point G R L g hv ha M (fun c => (D c).components M) h hp ht hu hy hw).congr' ?_
  filter_upwards with i
  simp only [δ,chargedBox,box_eq G L M D ((reciprocal_positive (hp i)).1) ((reciprocal_positive (hp i)).2)]

end UV.BoxLimit.Source
