import UV.CuspFinishBorel

/-! Integrate the selected thermal traces over the same depth for all
degrees of freedom. Only a.e. measurability is needed. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory MeasureTheory.Measure UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal

abbrev depthVolume := MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)

/-- Bare preparation before the Gibbs weight. The tip control is needed
only on a neighbourhood of zero. -/
structure CuspDensity (w : ℝ → ℝ) (A : ℝ) : Prop where
  integrable : IntegrableOn w (Ioc 0 1)
  nonneg : ∀ r∈Ioc 0 1, 0≤w r
  normalized : ∫ r in Ioc 0 1, w r = 1
  tip : ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ r∈Ioc 0 1, r≤δ → w r ≤ C*r^4*exp (-A/r^3)

theorem cusp_normalize {A B Z₀ : ℝ} (hgap : B<A) (hB : 0≤B) (hZ₀ : 0≤Z₀)
    {w Z : ℝ → ℝ} (hw : CuspDensity w A) (hZ : AEMeasurable Z depthVolume)
    (hz : ∀ r ∈ Ioc 0 1, 0<Z r ∧ Z r ≤ Z₀*exp (B/r^3)) :
    (∀ n : ℕ, IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1)) ∧
    0 < (∫ r in Ioc 0 1, w r*Z r) ∧ IsProbabilityMeasure (weightedDepth w Z) := by
  obtain ⟨C,δ,hC,hδ,htip⟩ := hw.tip
  let F := fun r : ℝ => Z₀*exp (B/r^3)
  have bound := thermal_depth_moments hgap hB hC hδ hZ₀ w F hw.integrable hw.nonneg htip
    (by unfold F; fun_prop) (fun r _ => ⟨mul_nonneg hZ₀ (exp_pos _).le,le_rfl⟩)
  have moments (n : ℕ) : IntegrableOn (fun r => w r*Z r*r⁻¹^n) (Ioc 0 1) := by
    apply (bound n).mono' ((hw.integrable.aestronglyMeasurable.mul hZ.aestronglyMeasurable).mul
      (measurable_id.inv.pow_const n).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hn := pow_nonneg (inv_nonneg.mpr hr.1.le) n
    change ‖w r*Z r*r⁻¹^n‖ ≤ w r*F r*r⁻¹^n
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw.nonneg r hr) (hz r hr).1.le) hn)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz r hr).2 (hw.nonneg r hr)) hn
  let W := fun r => w r*Z r
  have hi : Integrable W depthVolume := by simpa [W] using moments 0
  have w0 : 0 ≤ᵐ[depthVolume] w := (ae_restrict_mem measurableSet_Ioc).mono hw.nonneg
  have W0 : 0 ≤ᵐ[depthVolume] W :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => mul_nonneg (hw.nonneg r hr) (hz r hr).1.le)
  have hpos : 0 < ∫ r, W r ∂depthVolume := by
    apply (integral_pos_iff_support_of_nonneg_ae W0 hi).mpr
    have same : Function.support W =ᵐ[depthVolume] Function.support w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply propext
      change (w r*Z r≠0) ↔ w r≠0
      simp [(hz r hr).1.ne']
    rw [measure_congr same]
    exact (integral_pos_iff_support_of_nonneg_ae w0 hw.integrable).mp (hw.normalized ▸ zero_lt_one)
  refine ⟨moments,hpos,⟨?_⟩⟩
  change _ * (depthVolume.withDensity (fun r => ENNReal.ofReal (W r))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi W0]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

theorem depth_dominated (w Z : ℝ → ℝ) : weightedDepth w Z ≪ depthVolume :=
  (withDensity_absolutelyContinuous _ _).smul_left _

/-- Mixing preserves both sum rules, strict positivity of the squared
transition energy a.e., and hence the same low-energy concentration. -/
theorem WeightLaws.bind {k : ℝ} (hk : 0<k) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : ℝ → Measure ℝ) (hρ : AEMeasurable ρ ν) (h : ∀ᵐ r ∂ν, WeightLaws k (ρ r)) :
    WeightLaws k (ν.bind ρ) := by
  let η := ν.bind ρ
  have mass : η univ = 1 := by
    rw [show η=ν.bind ρ from rfl,bind_apply MeasurableSet.univ hρ]
    calc
      _ = ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂ν := lintegral_congr_ae (h.mono fun _ hr => hr.2.1)
      _ = _ := by simp
  have pos : ∀ᵐ s ∂η, 0<s := by
    rw [ae_iff]
    change (ν.bind ρ) {s : ℝ | ¬0<s} = 0
    have hb : MeasurableSet {s : ℝ | ¬0<s} := (measurableSet_lt measurable_const measurable_id).compl
    rw [bind_apply hb hρ]
    calc
      _ = ∫⁻ _ : ℝ, (0:ℝ≥0∞) ∂ν := lintegral_congr_ae (h.mono fun _ hr => ae_iff.mp hr.1)
      _ = 0 := by simp
  have mom : ∫⁻ s, ENNReal.ofReal s ∂η = ENNReal.ofReal (k^2) := by
    rw [show η=ν.bind ρ from rfl,lintegral_bind (f := fun s : ℝ => ENNReal.ofReal s) hρ
      measurable_id.ennreal_ofReal.aemeasurable]
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal (k^2) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [h] with r hr
        rw [← ofReal_integral_eq_lintegral_ofReal hr.2.2.1 (hr.1.mono fun _ h' => h'.le),hr.2.2.2.1]
      _ = _ := by simp
  have nn : 0 ≤ᵐ[η] (fun s : ℝ => s) := pos.mono (fun _ hs => hs.le)
  have hi : Integrable (fun s : ℝ => s) η :=
    (lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable nn).mp
      (mom ▸ ENNReal.ofReal_ne_top)
  have he : (∫ s, s ∂η)=k^2 := by
    rw [integral_eq_lintegral_of_nonneg_ae nn measurable_id.aestronglyMeasurable,mom,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  exact ⟨pos,mass,hi,he,low_energy_fraction η hk.ne' mass pos hi he⟩

end UV.ThermalPair.Smeared.Interaction.Cube
