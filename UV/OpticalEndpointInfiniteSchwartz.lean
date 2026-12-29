import UV.OpticalEndpointInfiniteUnfixed

/-! A joint Schwartz packet can cross every exceptional transfer. A measure-preserving shear removes the other independent transfers before the spanning-tree estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}
variable (G : CTPacketGraph E n) [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

theorem open_flow_m (i : E) : Measurable (fun x : Reduced G R=>openFlow G R x i) := by
  have e (b : Out G) : inject (fromMarked G b)=G.injection (inject b) := by
    funext j
    by_cases h:j∈G.marked
    · simp [inject,fromMarked,CTPacketGraph.injection,h]
    · simp only [inject,fromMarked,CTPacketGraph.injection,dif_neg h]
      ext k;cases k using Fin.cases <;> simp [time_pack,pack_succ]
  unfold openFlow flow
  simp_rw [e]
  exact space_m.comp ((G.measurable_lift R i).comp
    ((inject_m.comp measurable_fst).prodMk (inject_m.comp measurable_snd)))

theorem free_routed_m (h : ℝ) : Measurable (freeRouted G R h) :=
  Finset.measurable_prod _ fun i _=>(line_m G h i).comp (open_flow_m G R i)

open scoped SchwartzMap
variable {J : Type} [Fintype J]

abbrev PacketSpace (J : Type) := (J → Spatial) × (Reduced G R)

omit [Fintype E] [DecidableEq E] in
theorem packet_envelope (ψ : 𝓢((Out G) × (J → Spatial),ℂ)) :
    ∃ B : (J → Spatial) → ℝ, Integrable B ∧ ∀ x y, ‖ψ (x,y)‖ ≤ B y := by
  classical
  haveI : (volume : Measure (J → Spatial)).IsAddHaarMeasure := inferInstance
  haveI : (volume : Measure (J → Spatial)).HasTemperateGrowth := Measure.IsAddHaarMeasure.instHasTemperateGrowth
  let N := (volume : Measure (J → Spatial)).integrablePower
  let C := 2 ^ N * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ N 0 ψ)
  refine ⟨fun y => C * (1 + ‖y‖) ^ (-(N : ℝ)),
    (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure (J → Spatial))).const_mul C,?_⟩
  intro x y
  have hp : ‖y‖ ^ N * ‖ψ (x,y)‖ ≤ SchwartzMap.seminorm ℝ N 0 ψ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) _)
      (norm_nonneg _)).trans (SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ N (x,y))
  simpa only [pow_zero,one_mul,zero_add] using
    (SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
      (norm_nonneg y) (norm_nonneg (ψ (x,y)))
      (SchwartzMap.norm_le_seminorm ℝ ψ (x,y)) (by simpa only [zero_add] using hp))

def shear (a : (J → Spatial) → (Out G)) (z : PacketSpace G R J) : PacketSpace G R J :=
  (z.1,z.2+(a z.1,0))

theorem shear_preserving {a : (J → Spatial) → (Out G)} (ha : Measurable a) :
    MeasurePreserving (shear G R a) volume volume := by
  haveI : (volume : Measure ((Reduced G R))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Out G)) (volume : Measure (SpatialChart R))
  have hm : Measurable (fun z : PacketSpace G R J => z.2+(a z.1,(0 : SpatialChart R))) :=
    measurable_snd.add ((ha.comp measurable_fst).prodMk measurable_const)
  exact (MeasurePreserving.id (volume : Measure (J → Spatial))).skew_product
    (g := fun y (x : (Reduced G R)) => x+(a y,0)) hm (ae_of_all _ fun y =>
      (measurePreserving_add_right (volume : Measure ((Reduced G R))) (a y,0)).map_eq)

theorem schwartz_integrable {h : ℝ} (hh : 0<h)
    {a : (J→Spatial)→Out G} (ha : Measurable a)
    (ψ : 𝓢(Out G × (J→Spatial),ℂ)) :
    Integrable (fun z:PacketSpace G R J=>‖ψ (z.2.1,z.1)‖ * freeRouted G R h (shear G R a z).2) := by
  obtain ⟨B,hB,k⟩ := packet_envelope G ψ
  have hs := shear_preserving G R ha
  have m := (ψ.continuous.measurable.comp
    ((measurable_fst.comp (measurable_snd (α:=J→Spatial) (β:=Reduced G R))).prodMk measurable_fst)).norm
  apply (hs.integrable_comp_of_integrable (hB.mul_prod (free_integrable G R hh).norm)).mono'
    (m.mul ((free_routed_m G R h).comp (measurable_snd.comp hs.measurable))).aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_right (k _ _) (norm_nonneg _)

end ContinuousLoop

end UV.OpticalMoment
