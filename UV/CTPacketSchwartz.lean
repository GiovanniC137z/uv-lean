import UV.CTPacketFree
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! Act on arbitrary joint Schwartz functions of all independent
external momenta. At each nongrounded marked vertex retain one
distinguished incoming four-vector. Adding the signed sum of the
others is a measure-preserving shear. The Schwartz envelope ignores
the distinguished variables, hence requires no inverse transfer. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

open scoped SchwartzMap

variable [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)
  {L : E → Bool → Bool → OSFourSpace → ℝ}
  {J : Type} [Fintype J]

abbrev PacketSpace (J : Type) := (J → OSFourSpace) × G.Free R

omit [Fintype E] [DecidableEq E] in
theorem packet_envelope (ψ : 𝓢(G.Transfers × (J → OSFourSpace),ℂ)) :
    ∃ B : (J → OSFourSpace) → ℝ, Integrable B ∧ ∀ x y, ‖ψ (x,y)‖ ≤ B y := by
  classical
  haveI : (volume : Measure (J → OSFourSpace)).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (J → OSFourSpace)).HasTemperateGrowth := Measure.IsAddHaarMeasure.instHasTemperateGrowth
  let N := (volume : Measure (J → OSFourSpace)).integrablePower
  let C := 2 ^ N * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ N 0 ψ)
  refine ⟨fun y => C * (1 + ‖y‖) ^ (-(N : ℝ)),
    (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure (J → OSFourSpace))).const_mul C,?_⟩
  intro x y
  have hp : ‖y‖ ^ N * ‖ψ (x,y)‖ ≤ SchwartzMap.seminorm ℝ N 0 ψ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) _)
      (norm_nonneg _)).trans (SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ N (x,y))
  simpa only [pow_zero,one_mul,zero_add] using
    (SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
      (norm_nonneg y) (norm_nonneg (ψ (x,y)))
      (SchwartzMap.norm_le_seminorm ℝ ψ (x,y)) (by simpa only [zero_add] using hp))

def shear (a : (J → OSFourSpace) → G.Transfers) (z : G.PacketSpace R J) : G.PacketSpace R J :=
  (z.1,z.2+(a z.1,0))

theorem shear_preserving {a : (J → OSFourSpace) → G.Transfers} (ha : Measurable a) :
    MeasurePreserving (G.shear R a) volume volume := by
  haveI : (volume : Measure (G.Free R)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure G.Transfers) (volume : Measure (Chart R))
  have hm : Measurable (fun z : G.PacketSpace R J => z.2+(a z.1,(0 : Chart R))) :=
    measurable_snd.add ((ha.comp measurable_fst).prodMk measurable_const)
  exact (MeasurePreserving.id (volume : Measure (J → OSFourSpace))).skew_product
    (g := fun y (x : G.Free R) => x+(a y,0)) hm (ae_of_all _ fun y =>
      (measurePreserving_add_right (volume : Measure (G.Free R)) (a y,0)).map_eq)

def packetWeight (L : E → Bool → Bool → OSFourSpace → ℝ)
    (a : (J → OSFourSpace) → G.Transfers) (ψ : 𝓢(G.Transfers × (J → OSFourSpace),ℂ))
    (z : G.PacketSpace R J) :=
  ψ (z.2.1,z.1) * G.weight R L (G.injection (z.2.1+a z.1)) z.2.2

theorem packet (hL : CTPacketInput L)
    {a : (J → OSFourSpace) → G.Transfers} (ha : Measurable a)
    (ψ : 𝓢(G.Transfers × (J → OSFourSpace),ℂ)) :
    Measurable (G.packetWeight R L a ψ) ∧ Integrable (G.packetWeight R L a ψ) := by
  obtain ⟨hf,hi⟩ := G.free R hL
  obtain ⟨B,hB,h⟩ := G.packet_envelope ψ
  have hs := G.shear_preserving R ha
  have he (z : G.PacketSpace R J) :
      G.packetWeight R L a ψ z = ψ (z.2.1,z.1) * G.freeWeight R L (G.shear R a z).2 := by
    simp only [packetWeight,freeWeight,shear,Prod.fst_add,Prod.snd_add,add_zero]
  have hw : Measurable (G.packetWeight R L a ψ) := by
    rw [funext he]
    exact (ψ.continuous.measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (hf.comp (measurable_snd.comp hs.measurable))
  refine ⟨hw,?_⟩
  apply (hs.integrable_comp_of_integrable (hB.mul_prod hi.norm)).mono' hw.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

end CTPacketGraph
end UV.SectorPlane
