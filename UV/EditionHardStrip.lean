import UV.EditionHardMean

/-! Differentiate the rooted response under its stated strip majorants.
A translation identity throughout the strip kills both chord moments. -/
noncomputable section
namespace UV.EditionHard
open MeasureTheory Set Real Filter Metric
open scoped Topology

variable {ι : Type*} [MeasurableSpace ι]

structure Dominated (μ : Measure ι) (f : ι → ℝ → ℝ) : Prop where
  measurable : ∀ᶠ x in 𝓝 (0:ℝ), AEStronglyMeasurable (fun i => f i x) μ
  initial : Integrable (fun i => f i 0) μ
  dmeas : AEStronglyMeasurable (fun i => deriv (f i) 0) μ
  strip : ∃ (ε : ℝ) (g : ι → ℝ), 0<ε ∧ Integrable g μ ∧
    ∀ᵐ i ∂μ, ∀ t ∈ ball (0:ℝ) ε, DifferentiableAt ℝ (f i) t ∧ ‖deriv (f i) t‖ ≤ g i

theorem Dominated.at_zero {μ : Measure ι} {f : ι → ℝ → ℝ} (h : Dominated μ f) :
    Integrable (fun i => deriv (f i) 0) μ ∧
    HasDerivAt (fun x => ∫ i, f i x ∂μ) (∫ i, deriv (f i) 0 ∂μ) 0 := by
  obtain ⟨ε,g,he,hg,hd⟩ := h.strip
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t i => f i t)
    (F':=fun t i => deriv (f i) t) he h.measurable h.initial h.dmeas _ hg
  · exact hd.mono fun i hi x hx => (hi x hx).1.hasDerivAt
  · exact hd.mono fun i hi x hx => (hi x hx).2

open UV.HeatMaxwell

def angular (U x : ℝ) := (∫ n : HeatUnitSphere, second (U+x) ((√x*n.1 1)^2) ((√x*n.1 2)^2)
      ∂(volume : Measure UV.ScalarMomentum).toSphere) / (2*π^2)

def single (U : ℝ) := ∫ x in Ioi (0:ℝ), x * angular U x

theorem single_value {U : ℝ} (hu : 0<U) : single U = ∫ x in Ioi (0:ℝ), x * averaged U x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0<x := hx
  simp only [angular,mean hx'.le hu]
  field_simp

theorem angular_pair :
    (∫ t in Ioi (1:ℝ), 2/t^3 * (single 1 - single (1+t))) = pair := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0<t := zero_lt_one.trans ht
  simp only [single_value zero_lt_one,single_value (show 0<1+t by positivity)]

theorem strip_slope (μ : Measure ι)
    (Λ B J : ι → ℝ → ℝ) (R : ι → ℝ) (F : ℝ → ℝ)
    (hl : ∀ i, DifferentiableAt ℝ (Λ i) 0)
    (hb : ∀ i, DifferentiableAt ℝ (B i) 0) (hj : ∀ i, DifferentiableAt ℝ (J i) 0)
    (hF : ∀ᶠ X in 𝓝 (0:ℝ), 16*π^2*F X = ∫ i, rooted (Λ i) (B i) (J i) (R i) X ∂μ)
    (hJ : ∀ᶠ X in 𝓝 (0:ℝ), (∫ i, J i X ∂μ) = 0)
    (hi : Dominated μ (fun i => rooted (Λ i) (B i) (J i) (R i)))
    (hiJ : Dominated μ J) (hiB : Integrable (fun i => deriv (B i) 0) μ)
    (hB : (∫ i, deriv (B i) 0 ∂μ) = ∫ t in Ioi (1:ℝ), 2/t^3 * (single 1 - single (1+t))) :
    -(16*π^2*deriv F 0) = 8/15*(1-log 2) + (16*π^2*F 0)/(248+2) := by
  have hd : HasDerivAt (fun t => 16*π^2*F t)
      (∫ i, deriv (rooted (Λ i) (B i) (J i) (R i)) 0 ∂μ) 0 :=
    hi.at_zero.2.congr_of_eventuallyEq hF
  have hz : HasDerivAt (fun _ : ℝ => (0:ℝ)) (∫ i, deriv (J i) 0 ∂μ) 0 :=
    hiJ.at_zero.2.congr_of_eventuallyEq (EventuallyEq.symm hJ)
  have he := hd.deriv
  rw [deriv_const_mul_field] at he
  exact signed_slope μ Λ B J R F hl hb hj hF.self_of_nhds he hi.initial hiB
    hiJ.initial hiJ.at_zero.1 hJ.self_of_nhds (hz.unique (hasDerivAt_const ..)) (hB.trans angular_pair)

end UV.EditionHard
