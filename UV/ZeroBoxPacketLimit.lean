import UV.ZeroBoxStar
import UV.ZeroBoxRapid
import UV.ZeroBoxPacketSum

/-! Convergence against arbitrary joint Schwartz packets in the independent transfer and relative external coordinates. No uniform lower bound on an external momentum is used. -/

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

def test (Y : G.PacketSpace R J → ℂ) (z : G.PacketSpace R J) : ℂ :=
  Y z * (ψ (z.2.1,z.1) * packetLine G R g L z.2 (a:=a))

include hv ha in
theorem test_meas {Y : G.PacketSpace R J → ℂ} (hy : Measurable Y) :
    Measurable (test G R g L ψ Y (a:=a)) :=
  hy.mul ((ψ.continuous.measurable.comp
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      ((packetLine_meas G R g L hv ha).comp measurable_snd))

variable {d : ℕ → ℝ} (hd : ∀ i,0<d i) (hd' : ∀ i,d i≤1) (ht : Tendsto d atTop (𝓝 0))
  {Y : ℕ → G.PacketSpace R J → ℂ} {y : G.PacketSpace R J → ℂ}
  (hm : ∀ i,Measurable (Y i)) {A : ℝ} (hA : 0≤A)
  (hb : ∀ i z,‖Y i z‖≤A)
  (hc : ∀ᵐ z : G.PacketSpace R J,
    Tendsto (fun i => Y i (readCell G R (d i) z)) atTop (𝓝 (y z)))

theorem packet_nonzero : ∀ᵐ z : G.PacketSpace R J,∀ i,point (G.liftFlow R z.2 i) ≠ 0 :=
  (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure (J → V)))
    (ν:=(volume : Measure (G.Free R)))).ae (all_nonzero G R)

include hv ha hd hd' ht hm hA hb hc in
theorem packet_limit :
    Tendsto (fun i => ∫ z,test G R g L ψ (Y i) (emitPacket G R (d i) z) (a:=a)
      ∂packetMeasure G R J (d i)) atTop (𝓝 (∫ z,test G R g L ψ y z (a:=a))) := by
  obtain ⟨D⟩ := G.aug_routing R
  have H i := packet_sum G R (hd i) (test_meas G R g L hv ha ψ (hm i))
  simp_rw [H]
  obtain ⟨B,hB,h⟩ := cell_envelope G ψ
  let F := freeMajor G R v a (max 1 (K v a 1)) (freeCost G R D)
  have hF : Integrable F := free_integrable G R D v ha _ _
  apply tendsto_integral_of_dominated_convergence
    (fun z : G.PacketSpace R J => A*(B z.1*F z.2))
  · exact fun i => ((test_meas G R g L hv ha ψ (hm i)).comp
      (read_meas G R (d i))).aestronglyMeasurable
  · exact (hB.mul_prod hF).const_mul A
  · intro i
    filter_upwards [packet_nonzero G R (J:=J)] with z hz
    rw [test,norm_mul,norm_mul]
    have he := h (d i) (hd i) (hd' i) (sample (d i) ∘ z.2.1) z.1
    exact mul_le_mul (hb i _) (mul_le_mul he
      (free_sampled G R g L hv ha D (hd i) (hd' i) z.2 hz)
      (norm_nonneg _) ((norm_nonneg _).trans he)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA
  filter_upwards [hc,packet_nonzero G R (J:=J)] with z hz hz'
  have he := read_limit G R hd ht z
  have he₁ := (continuous_fst.tendsto z).comp he
  have he₂ := (continuous_snd.tendsto z).comp he
  have he₃ := (continuous_fst.tendsto z.2).comp he₂
  exact hz.mul (((ψ.continuous.tendsto _).comp
    (he₃.prodMk_nhds he₁)).mul (packetLine_cont G R g L hv he₂ hz'))

end UV.BoxLimit