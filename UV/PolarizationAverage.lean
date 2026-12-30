import UV.PolarizationCosts

/-! An arbitrary probability average of unit polarizations and a fixed
radial law. The same scalar readout occurs at both external slots. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane

def measured (m σ e : ℝ) (p : OSFourSpace) (u : ConeUnitDirection) :=
  ∫ k,relativePolarization m σ e u p k

theorem averaged {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (u : Y → ConeUnitDirection) (ν : Measure ℝ) (σ : ℝ → ℝ)
    (hs : ∀ᵐ r ∂ν,0<σ r) :
    ∃ C : ℝ,0≤C ∧ ∀ {m : ℝ},0<m → ∀ (e : ℝ) (p : OSFourSpace),
    let X := ‖p‖^2
    let weight := fun r => exp (-2*r*sqrt X)
    let f := fun r => weight r*(∫ y, measured m (σ r) e p (u y) ∂μ)
    Integrable (fun r => weight r*widthCost m (σ r)) ν →
    AEStronglyMeasurable f ν →
    Integrable f ν ∧ |∫ r,f r ∂ν| ≤ C*e^2 * ∫ r, weight r*widthCost m (σ r) ∂ν := by
  obtain ⟨C,hC,H⟩ := separate
  refine ⟨C,hC,?_⟩
  intro m hm e p X weight f hi hf
  have bound : ∀ᵐ r ∂ν,‖f r‖ ≤ C*e^2*(weight r*widthCost m (σ r)) := by
    filter_upwards [hs] with r hr
    have hp : ‖∫ y, measured m (σ r) e p (u y) ∂μ‖≤C*e^2*widthCost m (σ r) := by
      have hp' := norm_integral_le_of_norm_le (μ:=μ)
        (integrable_const (C*e^2*widthCost m (σ r))) (f:=fun y => measured m (σ r) e p (u y))
        (ae_of_all _ fun y => (norm_integral_le_integral_norm _).trans (H hm e hr (u y) p).2)
      simpa using hp'
    have hw : 0<weight r := exp_pos _
    dsimp only [f]
    rw [norm_mul,Real.norm_of_nonneg hw.le,mul_left_comm (C*e^2)]
    exact mul_le_mul_of_nonneg_left hp hw.le
  have H' := hi.const_mul (C*e^2)
  refine ⟨H'.mono' hf bound,?_⟩
  rw [←Real.norm_eq_abs,←integral_const_mul]
  exact norm_integral_le_of_norm_le H' bound

end UV.RelativeSoft
