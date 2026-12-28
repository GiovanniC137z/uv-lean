import UV.ZeroBoxPrice
import UV.ZeroBoxLimit

/-! The box coefficient at fixed nonexceptional transfers, with any finite number of retained external momenta or other continuous parameters. Both sides have the direct, unscaled photon and endpoint factors. -/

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

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {d : ℕ → ℝ} {b : ℕ → Fin n → V} {t : Fin n → V}

def transfer (z : (X × (Fin n → V)) × Chart R) := R.flow z.1.2 z.2

omit [MeasurableSpace X] in
theorem transfer_cont : Continuous (transfer G R (X:=X)) :=
  continuous_pi fun i => (flow_cont R i).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

omit [TopologicalSpace X] in
theorem transfer_meas : Measurable (transfer G R (X:=X)) :=
  measurable_pi_lambda _ fun i => (flow_cont R i).measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem emitted_grid (d : ℝ) (z : Tick) : Grid d (point (emit d z)) := by
  rw [point,emit,MeasurableEquiv.apply_symm_apply]
  exact fun j => ⟨z.2 j,rfl⟩

include hv ha in
theorem moving_external (h : MeshData G d b t) {x : ℕ → X} {u : X}
    (hu : Tendsto x atTop (𝓝 u))
    {F : ℝ → (X × (Fin n → V)) × Chart R → ℂ} {f : (X × (Fin n → V)) × Chart R → ℂ}
    (he : Estimates G L (transfer G R) F f) :
    Tendsto (fun i => ∫ z,F (d i) ((x i,b i),emit (d i) ∘ z) *
        (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,f ((u,t),z) * (direct G g L a (R.flow t z) : ℂ))) := by
  let Y := fun i z => normalized G L (transfer G R) F (d i) ((x i,b i),z)
  let y := fun z => normalizedLimit G L (transfer G R) f ((u,t),z)
  obtain ⟨A,hA,hb⟩ := he.bounded
  have hm (i) : Measurable (Y i) :=
    (he.normal_meas (transfer_meas G R) (h.positive i) (h.small i)).comp
      (measurable_const.prodMk measurable_id)
  have hy : Measurable y :=
    (he.target_meas (transfer_meas G R)).comp (measurable_const.prodMk measurable_id)
  have ht : ∀ᵐ z : Chart R,Tendsto (fun i => Y i (sample (d i) ∘ z)) atTop (𝓝 (y z)) := by
    filter_upwards [ae_nonzero G R h.regular] with z hz
    exact he.normal_limit h.positive h.small h.zero
      ((hu.prodMk_nhds h.limit).prodMk_nhds (sample_tendsto h.positive h.zero z))
      (transfer_cont G R).continuousAt hz
  have H := fixed_limit G R g L hv ha h hm hy hA
    (fun i _ => hb _ (h.positive i) (h.small i) _) ht
  have h₁ i (z : R.Chord → Tick) :
      Y i (emit (d i) ∘ z) * photon G R g L a (b i) (emit (d i) ∘ z) =
        F (d i) ((x i,b i),emit (d i) ∘ z) *
          (direct G g L a (R.flow (b i) (emit (d i) ∘ z)) : ℂ) :=
    paid_grid G g L (h.positive i) (h.small i)
      (flow_grid G R (h.grid i) (z:=emit (d i) ∘ z) (fun _ => emitted_grid _ _)) _
  have h₂ : (∫ z,y z*photon G R g L a t z) = ∫ z,f ((u,t),z) * (direct G g L a (R.flow t z) : ℂ) :=
    integral_congr_ae ((ae_nonzero G R h.regular).mono fun z hz =>
      paid_continuum G g L hz _)
  simp_rw [h₁,h₂] at H
  exact H

end UV.BoxLimit