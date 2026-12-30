import UV.ZeroBoxUniformPacket
import UV.ZeroBoxUniformRead

/-! The difference of the two actual finite-grid coefficients tends to zero. The measurable choices agree off the singular directions. No pointwise equality of the lattice sums is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

open Source
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
  (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
  {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {J : Type} [Fintype J] {I : Type} [Fintype I] {b : I → Pol}
  (P : ∀ i,Selection (b i)) (Q : ∀ i,Selection (b i))
  (l : I → J ⊕ ↥G.marked)
  (k : I → Fin 3)
  (ψ : SchwartzMap (G.Transfers × (J → V)) ℂ)
  {y : G.PacketSpace R J → T → V} (hy : Continuous y)
  {w : G.PacketSpace R J → ℂ} (hw : Amplitude M g a (readFlow G R) w)
  (s : Sides)

include hv ha hy hw

theorem choice_independent :
    Tendsto (fun i => (∫ z, weight P (fun j => column G R (l j)) k (emitPacket G R (s.step i) z) *
        tested G R g L ψ (chargedBox (readFlow G R) y w (fun c => (D c).boxValue M) (s.step i))
          (emitPacket G R (s.step i) z) (a:=a)
          ∂packetMeasure G R J (s.step i)) -
      ∫ z, weight Q (fun j => column G R (l j)) k (emitPacket G R (s.step i) z) *
        tested G R g L ψ (chargedBox (readFlow G R) y w (fun c => (D c).boxValue M) (s.step i))
          (emitPacket G R (s.step i) z) (a:=a)
          ∂packetMeasure G R J (s.step i)) atTop (𝓝 0) := by
  have h (U : ∀ i,Selection (b i)) := polarized_packets G R L g hv ha M D U
    (fun j => column G R (l j)) k (fun j => column_onto G R (l j)) ψ hy hw s
  simpa only [sub_self] using (h P).sub (h Q)

end UV.BoxLimit.Uniform
