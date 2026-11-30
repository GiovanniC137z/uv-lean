import UV.ThermalPairWeakDyson

/-! Strict photon broadening from the exact measure identity and an upward
current entry. The two signs above and below the free shell are consequences
of the same normalized first moment. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

theorem current_spectral_mass {ι : Type*} {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (E : ι → ℝ) (J : ι → ι → ℂ) (ij : Upward E) (entry : J ij.val.1 ij.val.2≠0) :
    0<gibbsSpectrum β Z E J univ := by
  rw [gibbsSpectrum,Measure.sum_apply _ MeasurableSet.univ]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum ij)
  simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_of_mem (mem_univ _),
    Pi.one_apply,smul_eq_mul,mul_one]
  exact ENNReal.ofReal_pos.mpr (mul_pos (gibbs_factor_pos hβ hZ ij) (sq_pos_of_pos (norm_pos_iff.2 entry)))

/-- The exact weighted measure identity and a nonzero current transition
force both sides of the free shell and strict resolvent enhancement. -/
theorem spread_from_measure {ι : Type*} {β Z k c : ℝ} (hβ : 0<β) (hZ : 0<Z) (hc : c≠0)
    (E : ι → ℝ) (A J : ι → ι → ℂ) (ij : Upward E) (entry : J ij.val.1 ij.val.2≠0)
    (mass : gibbsSpectrum β Z E A univ=1)
    (moment : Integrable (fun s => s) (gibbsSpectrum β Z E A))
    (mean : (∫ s, s ∂gibbsSpectrum β Z E A)=k^2)
    (transition : (gibbsSpectrum β Z E A).withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) =
      ENNReal.ofReal (c^2) • gibbsSpectrum β Z E J) :
    let ρ := gibbsSpectrum β Z E A
    0<ρ (Ioo 0 (k^2)) ∧ 0<ρ (Ioi (k^2)) ∧
      ∀ x : ℝ, 0<x → (x+k^2)⁻¹ < energyResolvent ρ x := by
  intro ρ
  have hp := current_spectral_mass hβ hZ E J ij entry
  have off : 0<ρ (({k^2}:Set ℝ)ᶜ) := by
    by_contra! h
    have ae : ∀ᵐ s ∂ρ, s=k^2 := ae_iff.mpr (bot_unique h)
    have zz : (∫⁻ s, ENNReal.ofReal ((s-k^2)^2) ∂ρ)=0 := by
      calc
        _ = ∫⁻ s, (0:ℝ≥0∞) ∂ρ := lintegral_congr_ae (ae.mono (by intro s hs; simp [hs]))
        _ = _ := by simp
    have hv := congrArg (fun μ : Measure ℝ => μ univ) transition
    change (ρ.withDensity (fun s => ENNReal.ofReal ((s-k^2)^2))) univ =
      (ENNReal.ofReal (c^2) • gibbsSpectrum β Z E J) univ at hv
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,zz,Measure.smul_apply,smul_eq_mul] at hv
    exact (ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero hc),hp⟩).ne' hv.symm
  letI : IsProbabilityMeasure ρ := ⟨mass⟩
  have pos := gibbs_positive_energy β Z E A
  obtain ⟨low,high⟩ := mass_on_both_sides (k^2) pos moment mean off
  exact ⟨low,high,fun x hx => (spread_resolvent hx (pos.mono fun _ h => h.le) moment mean off).1⟩

end UV.ThermalPair
