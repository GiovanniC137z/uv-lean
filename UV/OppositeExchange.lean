import UV.OppositeNecessity

/-! Exchanging the two exceptional starting modes also exchanges the duration powers. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

def mass (d : ℝ) (f : (Fin 2 → ℝ) → ℝ≥0∞) (α β : ℝ) :=
  ∫⁻ w in box 1 d,f w*power ![α,β] w

theorem swap_mass (d : ℝ) (f : ℝ → ℝ → ℝ≥0∞) (α β : ℝ) :
    mass d (fun w => f (w 1) (w 0)) α β = mass d (fun w => f (w 0) (w 1)) β α := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) σ
  have he : MeasurePreserving e volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 => (volume : Measure ℝ)) σ
  have h₀ (w : Fin 2 → ℝ) : e w 1=w 0 := by
    simpa only [σ,Equiv.swap_apply_left] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) σ w 0
  have h₁ (w : Fin 2 → ℝ) : e w 0=w 1 := by
    simpa only [σ,Equiv.swap_apply_right] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) σ w 1
  rw [mass,mass,←lintegral_indicator (box_meas _ _),←lintegral_indicator (box_meas _ _),
    ←he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro w
  have hw : e w∈box 1 d ↔ w∈box 1 d := by
    rw [mem_box,mem_box]
    change (∀ i : Fin 2, 0<e w i ∧ e w i<d) ↔ (∀ i : Fin 2, 0<w i ∧ w i<d)
    simp only [Fin.forall_fin_two,h₀,h₁]
    exact and_comm
  by_cases h : w∈box 1 d
  · rw [indicator_of_mem (hw.mpr h),indicator_of_mem h]
    simp only [power_pair,h₀,h₁]
    rw [mul_comm (ENNReal.ofReal ((w 1)^_))]
  rw [indicator_of_notMem (mt hw.mp h),indicator_of_notMem h]

theorem density_iff (f : (Fin 2 → ℝ) → ℝ≥0∞) (hm : Measurable f)
    {ρ : (Fin 2 → ℝ) → ℝ≥0∞} (hi : Above ![α,β] d ρ) (lo : Below ![α,β] d ρ) :
    (∫⁻ w in box 1 d,f w*ρ w)<⊤ ↔ mass d f α β < ⊤ := by
  have ht := hm.mul (power_meas ![α,β])
  constructor
  · rintro h
    obtain ⟨c,hc,h'⟩ := lo
    apply ENNReal.lt_top_of_mul_ne_top_right _ (ENNReal.ofReal_pos.mpr hc).ne'
    apply ne_of_lt
    rw [mass,←lintegral_const_mul _ ht]
    apply lt_of_le_of_lt _ h
    apply lintegral_mono_ae
    filter_upwards [h'] with w hw
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl hw
  rintro h
  obtain ⟨C,_,h'⟩ := hi
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r:=C)) h)
  rw [mass,←lintegral_const_mul _ ht]
  apply lintegral_mono_ae
  filter_upwards [h'] with w hw
  rw [mul_left_comm (ENNReal.ofReal C)]
  exact mul_le_mul' le_rfl hw

end UV.OppositeShifts
