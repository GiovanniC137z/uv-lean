import UV.ZeroBoxSlots
import UV.ZeroBoxIncidence

/-! Factor the length of the primitive gradient into the measured Coulomb endpoint. Keep its remaining direction on the unit sphere at every retained spatial momentum. At the deleted harmonic its coefficient is set to zero. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph

def polar (p : Spatial) (hp : p≠0) : UnitVector Spatial :=
  ⟨‖p‖⁻¹ • p,by rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]⟩

def longitudinal (p : Spatial) (i : Fin 3) := p i/‖p‖

theorem longitudinal_polar {p : Spatial} (hp : p≠0) (i : Fin 3) :
    longitudinal p i=(polar p hp).val i := by
  simp [longitudinal,polar,div_eq_mul_inv,mul_comm]

theorem longitudinal_price (p : Spatial) (i : Fin 3) :
    ‖p‖*longitudinal p i=p i := by
  by_cases h : p=0
  · simp [h]
  unfold longitudinal
  field_simp [norm_ne_zero_iff.mpr h]

theorem longitudinal_bound (p : Spatial) (i : Fin 3) : ‖longitudinal p i‖≤1 := by
  by_cases h : p=0
  · simp [longitudinal,h]
  rw [longitudinal_polar h]
  exact (PiLp.norm_apply_le _ _).trans (polar p h).property.le

variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  {E : Type} {q : Z → E → V}

theorem regular_longitudinal (hq : Continuous q) (j : E × Bool) (i : Fin 3) :
    Regular q (fun z => (longitudinal
      (point (if j.2 then -q z j.1 else q z j.1)) i : ℂ)) := by
  let p := fun z => point (if j.2 then -q z j.1 else q z j.1)
  have hp : Continuous p := by
    apply spatial_continuous.comp
    by_cases h : j.2=true
    · simp only [if_pos h]
      exact ((continuous_apply _).comp hq).neg
    · simp only [if_neg h]
      exact (continuous_apply _).comp hq
  have hc : Continuous (fun z => p z i) := (PiLp.continuous_apply 2 _ i).comp hp
  refine ⟨⟨Complex.continuous_ofReal.measurable.comp (hc.measurable.div hp.norm.measurable),
    1,fun z => ?_⟩,fun z hz => ?_⟩
  · rw [Complex.norm_real]
    exact longitudinal_bound _ _
  have hu : p z≠0 := by
    unfold p
    split
    · rw [show point (-q z j.1)= -point (q z j.1) from map_neg spaceProjection _]
      exact neg_ne_zero.mpr (hz _)
    exact hz _
  exact Complex.continuous_ofReal.continuousAt.comp
    (hc.continuousAt.div hp.norm.continuousAt (norm_ne_zero_iff.mpr hu))

theorem regular_polarization (b : Z → UnitVector Spatial)
    (hb : Continuous (fun z => (b z).val)) (i : Fin 3) :
    Regular q (fun z => ((b z).val i : ℂ)) := by
  have hc := Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp hb)
  refine ⟨⟨hc.measurable,1,fun z => ?_⟩,fun _ _ => hc.continuousAt⟩
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le _ i).trans (b z).property.le

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem moving_polarization {u : Z} {p : ℕ → Z} (h : Tendsto p atTop (𝓝 u))
    (b : Z → UnitVector Spatial) (hb : ContinuousAt (fun z => (b z).val) u) :
    Tendsto (fun n => (b (p n)).val) atTop (𝓝 (b u).val) := hb.tendsto.comp h

end UV.BoxLimit