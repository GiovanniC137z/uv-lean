import UV.NeutralTipPreparedTilt
import UV.OpticalBulkNeutralTransfer

/-! Unsplit optical bulk insertions against the continuous neutral
Friedrichs preparation of the quartic radial Hamiltonian. -/
noncomputable section
namespace UV.OpticalBulk
open MeasureTheory Real Set UV.OpticalPairVolume
open scoped ENNReal

/-- The momentum bound for the charged path vacuum is uniform over all
insertion endpoints for the constructed radial law. -/
theorem neutral_prepared_bulk_rows {ι : Type*} [Fintype ι] {T m κ α L γ : ℝ} (hT : 0<T)
    (hm : 0<m) (hk : 0<κ) (ha : 0<α) (hL : 1≤L) (hγ : 0≤γ) (v : ℝ) (j : ℕ)
    (subcrit : ((3+(j:ℝ))*α/2)<2)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0)
    {d : ℝ} (hd : 0<d) (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ t t' : ι → Icc (0:ℝ) T,
    (∫⁻ z, neutralVacuumInsertions t t' h δ m v κ α L γ j z
      ∂(neutralContinuousRadialLaw hT).prod (Measure.pi (fun _ => momentumMeasure))) ≤ C := by
  letI := neutral_reference_probability hT
  have read := neutral_vacuum_bulk_rows (ι:=ι) hT.le hm hk ha hL hγ v j subcrit
    (neutralReferenceLaw hT) (neutral_reference_wall hT) hh hc hsupp hd δ hδ
  rwa [neutral_reference_retilt] at read

/-- Independent integration of the actual bulk momenta and insertion
times is finite in the subcritical range. -/
theorem neutral_prepared_bulk_slab {ι : Type*} [Fintype ι] {T m κ α L γ : ℝ} (hT : 0<T)
    (hm : 0<m) (hk : 0<κ) (ha : 0<α) (hL : 1≤L) (hγ : 0≤γ) (v : ℝ) (j : ℕ)
    (subcrit : ((3+(j:ℝ))*α/2)<2)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0) :
    let δ := fun _ : Fin 3 => 2*π/L
    (∫⁻ z, neutralVacuumInsertions (timeAt hT.le z.1 false) (timeAt hT.le z.1 true) h δ m v κ α L γ j z.2
      ∂(slabTimesMeasure ι T).prod ((neutralContinuousRadialLaw hT).prod
        (Measure.pi (fun _ => momentumMeasure)))) < ⊤ := by
  letI := neutral_reference_probability hT
  have read := neutral_vacuum_bulk_slab (ι:=ι) hT.le hm hk ha hL hγ v j subcrit
    (neutralReferenceLaw hT) (neutral_reference_wall hT) hh hc hsupp
  rwa [neutral_reference_retilt] at read

end UV.OpticalBulk
