import UV.PolarizationLaw

noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩


theorem fixed {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (u : Y → ConeUnitDirection) (hu : Measurable u)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hr : ∀ᵐ r ∂ν,0<r)
    (σ : ℝ → ℝ) (hs : Measurable σ) (hp : ∀ r,0<σ r)
    (hi : Integrable (fun r => (σ r^4)⁻¹) ν) :
    ∃ C : ℝ,0≤C ∧ ∀ {m : ℝ},0<m → ∀ (e : ℝ) (p : OSFourSpace),
    let X := ‖p‖^2
    let weight := fun r => exp (-2*r*sqrt X)
    let f := fun r => weight r*(∫ y, measured m (σ r) e p (u y) ∂μ)
    Integrable (fun r => weight r*widthCost m (σ r)) ν ∧
    Integrable f ν ∧ |∫ r,f r ∂ν| ≤ C*e^2 * ∫ r, weight r*widthCost m (σ r) ∂ν := by
  obtain ⟨C,hC,H⟩ := averaged μ u ν σ (ae_of_all _ hp)
  refine ⟨C,hC,?_⟩
  intro m hm e p X weight f
  have hw : Measurable weight := by unfold weight;fun_prop
  have h3 : Integrable (fun r => (σ r^3)⁻¹) ν := by
    apply ((integrable_const 1).add hi).mono' ((hs.pow_const (3:ℕ)).inv.aestronglyMeasurable)
    filter_upwards with r
    have h := hp r
    simp only [Real.norm_eq_abs,abs_of_pos (show 0<(σ r^3)⁻¹ by positivity)]
    rcases le_total 1 (σ r) with h'|h'
    · exact (inv_le_one_of_one_le₀ (one_le_pow₀ h')).trans (le_add_of_nonneg_right (by positivity))
    · have h4 : σ r^4≤σ r^3 := by rw [pow_succ];exact mul_le_of_le_one_right (by positivity) h'
      exact (inv_anti₀ (by positivity) h4).trans (le_add_of_nonneg_left zero_le_one)
  have hc : Integrable (fun r => widthCost m (σ r)) ν :=
    (hi.const_mul (m⁻¹^2)).add (h3.const_mul m⁻¹)
  have wi : Integrable (fun r => weight r*widthCost m (σ r)) ν := by
    apply hc.mono (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards [hr] with r h
    change ‖weight r*widthCost m (σ r)‖ ≤ ‖widthCost m (σ r)‖
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sqrt_nonneg X)))
  have joint : Measurable (fun a : ℝ×Y => measured m (σ a.1) e p (u a.2)) :=
    response_m _ (hs.comp measurable_fst) (fun a => hp a.1) _ (hu.comp measurable_snd) hm e p
  exact ⟨wi,H hm e p wi (hw.mul joint.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable⟩

end UV.RelativeSoft
