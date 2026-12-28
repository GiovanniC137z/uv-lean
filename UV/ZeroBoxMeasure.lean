import UV.ZeroBoxSnap

/-! Normalization of the independent variables. The integer measure has mass d³ per mode, with d = 1/R. The common Fourier factor (2π)⁻³ can be applied before or after the limit. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped ENNReal
abbrev Tick := ℝ × Mode

def ticks (d : ℝ) : Measure Tick :=
  (volume : Measure ℝ).prod (ENNReal.ofReal (d^3) • (Measure.count : Measure Mode))

instance ticks_finite (d : ℝ) : SigmaFinite (ticks d) := by
  haveI : SigmaFinite (ENNReal.ofReal (d^3) • (Measure.count : Measure Mode)) := by
    change SigmaFinite ((d^3).toNNReal • (Measure.count : Measure Mode))
    infer_instance
  unfold ticks
  infer_instance

def collect (d : ℝ) (x : V) : Tick :=
  (x 0,index d (point x))

def emit (d : ℝ) (x : Tick) : V :=
  orderedPhotonChart.symm (x.1,node d x.2)

theorem emit_meas (d : ℝ) : Measurable (emit d) :=
  orderedPhotonChart.symm.measurable.comp (measurable_fst.prodMk
    ((measurable_of_countable (node d)).comp measurable_snd))

variable {d : ℝ} (hd : 0<d)

include hd

theorem index_volume :
    MeasurePreserving (index d) volume (ENNReal.ofReal (d^3) • Measure.count) := by
  refine ⟨index_meas d,?_⟩
  apply Measure.ext_of_singleton
  intro k
  let U := fun j => Ico (d*(k j:ℝ)) (d*((k j:ℝ)+1))
  have hu : MeasurableSet (univ.pi U) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have he : index d ⁻¹' {k} = (EuclideanSpace.measurableEquiv (Fin 3)) ⁻¹' univ.pi U := by
    ext x
    rw [mem_preimage,mem_singleton_iff,index_cell hd]
    change _ ↔ ∀ j ∈ (univ : Set (Fin 3)),x j ∈ U j
    simp only [mem_univ,forall_const,U]
  rw [Measure.map_apply (index_meas d) (measurableSet_singleton k),he,
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).measure_preimage
      hu.nullMeasurableSet,Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (univ.pi U) = _
  rw [Measure.pi_pi]
  have h (i) : volume (U i)=ENNReal.ofReal d := by
    rw [show U i=Ico _ _ from rfl,Real.volume_Ico]
    congr 1
    ring
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow hd.le]

theorem ticks_map : MeasurePreserving (collect d) volume (ticks d) := by
  have h := ((MeasurePreserving.id (μ:=(volume : Measure ℝ))).prod (index_volume hd)).comp
    ordered_photon_chart_preserving
  have he : collect d = (Prod.map id (index d)) ∘ orderedPhotonChart := by
    funext x
    simp [collect,point,Prod.map,ordered_photon_chart_time]
  rw [he]
  exact h

variable {I : Type} [Fintype I]

theorem independent_ticks :
    MeasurePreserving (fun z : I → V => collect d ∘ z) volume
      (Measure.pi (fun _ => ticks d)) :=
  measurePreserving_pi (fun _ => volume) (fun _ => ticks d)
    (f:=fun _ => collect d) (fun _ => ticks_map hd)

theorem lattice_eq {F : (I → V) → ℂ} (hF : Measurable F) :
    (∫ z,F (emit d ∘ z) ∂Measure.pi (fun _ : I => ticks d)) =
      ∫ z,F (sample d ∘ z) := by
  have hm : Measurable (fun z : I → Tick => F (emit d ∘ z)) :=
    hF.comp (measurable_pi_lambda _ (fun i => (emit_meas d).comp (measurable_pi_apply i)))
  rw [←(independent_ticks (I:=I) hd).map_eq,integral_map
    (independent_ticks hd).aemeasurable hm.aestronglyMeasurable]
  rfl

end UV.BoxLimit