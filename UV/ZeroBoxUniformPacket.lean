import UV.ZeroBoxTested
import UV.ZeroBoxUniformProduct

/-! Test the same charged derivatives by arbitrary Schwartz packets and products of transverse components. Even a lattice point exactly on an exceptional axis keeps its prescribed value. -/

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
  (P : ∀ i,Selection (b i)) (A : I → G.PacketSpace R J →ₗ[ℝ] Spatial)
  (k : I → Fin 3) (hA : ∀ i,Function.Surjective (A i))
  (ψ : SchwartzMap (G.Transfers × (J → V)) ℂ)
  {y : G.PacketSpace R J → T → V} (hy : Continuous y)
  {w : G.PacketSpace R J → ℂ} (hw : Amplitude M g a (readFlow G R) w)
  (s : Sides)


include hv ha hA hy hw

theorem polarized_packets :
    Tendsto (fun i => ∫ z, weight P A k (emitPacket G R (s.step i) z) *
        tested G R g L ψ (chargedBox (readFlow G R) y w (fun c => (D c).boxValue M) (s.step i))
          (emitPacket G R (s.step i) z) (a:=a)
          ∂packetMeasure G R J (s.step i)) atTop
      (𝓝 (∫ z, weight (fun i => standard (b i)) A k z *
        tested G R g L ψ (charged (readFlow G R) y w (fun c => (D c).limitValue M)) z (a:=a))) := by
  have h := charged_estimates G L M.mass_pos (readFlow_cont G R) hy
    (amplitude_regular M g _ hv ha (readFlow_cont G R) hw)
    (fun c => Components.toVertex M ((D c).components M))
  haveI : (volume : Measure (G.Free R)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure G.Transfers) (volume : Measure (Chart R))
  haveI : (volume : Measure (G.PacketSpace R J)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (J → V)) (volume : Measure (G.Free R))
  have hh := weight_ae P A k hA
  have hl := packet_weighted G R g L hv ha ψ s.positive s.small s.shrink h
    (weight_measurable P A k) (weight_le P A k) (hh.mono fun _ hx => hx.1)
  let f := charged (readFlow G R) y w (fun c => (D c).limitValue M)
  have he : (∫ z, weight P A k z * tested G R g L ψ f z (a:=a)) =
       ∫ z, weight (fun i => standard (b i)) A k z * tested G R g L ψ f z (a:=a) := by
    apply integral_congr_ae
    filter_upwards [hh] with z hz
    rw [hz.2]
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards with i
  simp only [chargedBox,box_eq G L M D (s.positive i) (s.small i)]

end UV.BoxLimit.Uniform
