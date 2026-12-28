import UV.ZeroBoxMeasure
import UV.ZeroBoxLift

/-! Normalized sums in every independent momentum, including the external variables after removing the single translation delta. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {J : Type} [Fintype J]

def readCell (d : ℝ) (x : G.PacketSpace R J) : G.PacketSpace R J :=
  (sample d ∘ x.1,cell G R d x.2)

omit [Fintype E] [DecidableEq E] [Fintype J] in
theorem read_meas (d : ℝ) : Measurable (readCell G R (J:=J) d) :=
  (measurable_pi_lambda _ (fun i => (sample_meas d).comp
    ((measurable_pi_apply i).comp measurable_fst))).prodMk
      ((cell_meas G R d).comp measurable_snd)

theorem read_limit {d : ℕ → ℝ} (hd : ∀ i,0<d i) (ht : Tendsto d atTop (𝓝 0))
    (x : G.PacketSpace R J) : Tendsto (fun i => readCell G R (d i) x) atTop (𝓝 x) :=
  (sample_tendsto hd ht x.1).prodMk_nhds (cell_limit G R hd ht x.2)

abbrev Indices (J : Type) := (J → Tick) × (↥G.marked → Tick) × (R.Chord → Tick)

def packetMeasure (J : Type) [Fintype J] (d : ℝ) : Measure (Indices G R J) :=
  (Measure.pi (fun _ : J => ticks d)).prod ((Measure.pi (fun _ : ↥G.marked => ticks d)).prod
    (Measure.pi (fun _ : R.Chord => ticks d)))

def emitPacket (d : ℝ) (x : Indices G R J) : G.PacketSpace R J :=
  (emit d ∘ x.1,emit d ∘ x.2.1,emit d ∘ x.2.2)

omit [Fintype E] [DecidableEq E] [Fintype J] in
theorem emit_packet_meas (d : ℝ) : Measurable (emitPacket G R (J:=J) d) :=
  (measurable_pi_lambda _ (fun i => (emit_meas d).comp
    ((measurable_pi_apply i).comp measurable_fst))).prodMk
    ((measurable_pi_lambda _ (fun i => (emit_meas d).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_pi_lambda _ (fun i => (emit_meas d).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))))

theorem packet_sum {d : ℝ} (hd : 0<d) {F : G.PacketSpace R J → ℂ} (hF : Measurable F) :
    (∫ z,F (emitPacket G R d z) ∂packetMeasure G R J d) = ∫ z,F (readCell G R d z) := by
  classical
  haveI : SFinite ((volume : Measure G.Transfers).prod (volume : Measure (Chart R))) :=
    Measure.prod.instSFinite
  have hm : Measurable (fun z => F (emitPacket G R d z)) := hF.comp (emit_packet_meas G R d)
  let h := (independent_ticks (I:=J) hd).prod ((independent_ticks (I:=↥G.marked) hd).prod
    (independent_ticks (I:=R.Chord) hd))
  unfold packetMeasure
  rw [←h.map_eq,integral_map h.aemeasurable
    hm.aestronglyMeasurable]
  rfl

end UV.BoxLimit