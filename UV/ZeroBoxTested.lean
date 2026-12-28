import UV.ZeroBoxAtPoint
import UV.ZeroBoxPacketLimit

/-! Joint packet convergence for direct photon marks. Every independent external spatial variable is summed with the same mesh as the internal chords. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)
open scoped SchwartzMap
variable {J : Type} [Fintype J]
variable (ψ : 𝓢(G.Transfers × (J → V),ℂ))

def readFlow (z : G.PacketSpace R J) := R.flow (G.injection z.2.1) z.2.2

omit [Fintype J] in
theorem readFlow_cont : Continuous (readFlow G R (J:=J)) :=
  continuous_pi fun i => (flow_cont R i).comp
    (((injection_cont G).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

omit [Fintype J] in
theorem readFlow_grid (d : ℝ) (z : Indices G R J) (i : E) :
    Grid d (point (readFlow G R (emitPacket G R d z) i)) := by
  refine flow_grid G R (b:=G.injection (emit d ∘ z.2.1)) (z:=emit d ∘ z.2.2)
    ?_ (fun _ => emitted_grid _ _) i
  intro j
  by_cases hj : j∈G.marked
  · simp only [injection,dif_pos hj,Function.comp_apply]
    exact emitted_grid _ _
  · simp only [injection,dif_neg hj,show point 0=0 from map_zero spaceProjection]
    exact grid_zero _

def tested (f : G.PacketSpace R J → ℂ) (z : G.PacketSpace R J) :=
  ψ (z.2.1,z.1) * (f z * (direct G g L a (readFlow G R z):ℂ))

include hv ha in
theorem packet_direct {d : ℕ → ℝ} (hd : ∀ i,0<d i) (hs : ∀ i,d i≤1)
    (ht : Tendsto d atTop (𝓝 0)) {F : ℝ → G.PacketSpace R J → ℂ}
    {f : G.PacketSpace R J → ℂ} (h : Estimates G L (readFlow G R) F f) :
    Tendsto (fun i => ∫ z,tested G R g L ψ (F (d i)) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop (𝓝 (∫ z,tested G R g L ψ f z (a:=a))) := by
  let Y := fun i => normalized G L (readFlow G R) F (d i)
  let y := normalizedLimit G L (readFlow G R) f
  obtain ⟨A,hA,hb⟩ := h.bounded
  have hm (i) : Measurable (Y i) :=
    h.normal_meas (readFlow_cont G R).measurable (hd i) (hs i)
  have hc : ∀ᵐ z : G.PacketSpace R J,
      Tendsto (fun i => Y i (readCell G R (d i) z)) atTop (𝓝 (y z)) := by
    filter_upwards [packet_nonzero G R (J:=J)] with z hz
    exact h.normal_limit hd hs ht (read_limit G R hd ht z) (readFlow_cont G R).continuousAt
      (fun e => hz (Sum.inl e))
  have H := packet_limit G R g L hv ha ψ hd hs ht hm hA (fun i => hb _ (hd i) (hs i)) hc
  have hl (i) (w : Indices G R J) :
      test G R g L ψ (Y i) (emitPacket G R (d i) w) (a:=a) =
        tested G R g L ψ (F (d i)) (emitPacket G R (d i) w) (a:=a) := by
    let z := emitPacket G R (d i) w
    change Y i z * (ψ (z.2.1,z.1) * (G.combined g a L (readFlow G R z):ℂ)) = _
    rw [mul_left_comm]
    exact congrArg (ψ (z.2.1,z.1) * ·)
      (paid_grid G g L (hd i) (hs i) (readFlow_grid G R _ w) (F (d i) z) (a:=a))
  have hr : (∫ z,test G R g L ψ y z (a:=a)) = ∫ z,tested G R g L ψ f z (a:=a) := by
    apply integral_congr_ae
    filter_upwards [packet_nonzero G R (J:=J)] with z hz
    change y z * (ψ (z.2.1,z.1) * (G.combined g a L (readFlow G R z):ℂ)) = _
    rw [mul_left_comm]
    exact congrArg (ψ (z.2.1,z.1) * ·)
      (paid_continuum G g L (q:=readFlow G R z) (fun e => hz (Sum.inl e)) (f z) (a:=a))
  simp_rw [hl,hr] at H
  exact H

end UV.BoxLimit