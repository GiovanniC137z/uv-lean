import UV.ClosedReturnWindow

/-! Normalized positive charge-squared differences for the vacuum and the
two-insertion response. The latter has two explicit external couplings. -/
noncomputable section
namespace UV.ClosedReturn
open Real Filter MeasureTheory Set UV.RevisionSpectrum
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω]

def reducedResponse (μ : Measure Ω) (Y L : Ω → ℝ) (u : ℝ) :=
  if u = 0 then ∫ ω,L ω^2 ∂μ
  else -(iteratedDeriv 2 (connectedProbe μ Y L (sqrt u)) 0)/u

theorem reduced_response_laplace (μ : Measure Ω) [IsFiniteMeasure μ] (Y L : Ω → ℝ)
    (mY : Measurable Y) (mL : Measurable L) (nn : ∀ᵐ ω ∂μ, 0≤Y ω)
    (hL : Integrable (fun ω => L ω^2) μ) {u : ℝ} (hu : 0≤u) :
    reducedResponse μ Y L u = positiveTransform μ (fun ω => L ω^2) Y u := by
  by_cases zero : u=0
  · simp [zero,reducedResponse,positiveTransform]
  · rw [reducedResponse,if_neg zero,connected_probe_second μ Y L mY mL nn hL,sq_sqrt hu]
    field_simp

private theorem diff_agrees {F G : ℝ → ℝ} {h : ℝ} (hh : 0≤h) (agree : ∀ u ≥ 0, F u=G u)
    (n : ℕ) (u : ℝ) (hu : 0≤u) : reciprocalDiff h n F u = reciprocalDiff h n G u := by
  induction n generalizing u with
  | zero => exact agree u hu
  | succ n ih => simp only [reciprocalDiff,ih u hu,ih (u+h) (add_nonneg hu hh)]

/-- The vacuum has ten differences in charge squared; the reduced connected
response has twelve. Restoring its factor of e² gives electric orders 20 and 26. -/
theorem closed_return_charge_orders (μ : Measure Ω) [IsFiniteMeasure μ] (Y L : Ω → ℝ)
    (mY : Measurable Y) (mL : Measurable L) (nn : ∀ᵐ ω ∂μ, 0≤Y ω)
    (hL : Integrable (fun ω => L ω^2) μ)
    (vac : ¬Integrable (fun ω => Y ω^10) μ) (probe : ¬Integrable (fun ω => L ω^2*Y ω^12) μ) :
    Tendsto (fun h => reciprocalDiff h 10 (positiveTransform μ (fun _ => 1) Y) 0 / h^10) (𝓝[>] 0) atTop ∧
    Tendsto (fun h => reciprocalDiff h 12 (reducedResponse μ Y L) 0 / h^12) (𝓝[>] 0) atTop := by
  refine ⟨divergent_transform_difference μ (fun _ => 1) Y (integrable_const _) mY
    (.of_forall fun _ => zero_le_one) nn 10 (by simpa using vac),?_⟩
  apply (divergent_transform_difference μ _ Y hL mY (.of_forall fun _ => sq_nonneg _) nn 12 probe).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [diff_agrees (show 0≤h from le_of_lt hh) (fun u hu => reduced_response_laplace μ Y L mY mL nn hL hu) 12 0 le_rfl]

end UV.ClosedReturn
