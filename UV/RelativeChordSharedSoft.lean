import UV.RelativeChordSoftWidth
import UV.RelativeChordSoftLimit
import UV.RelativeChordSoftIsotropy
import UV.HeatLinkGraphDepth

/-! Soft two-probe limit under one common fluctuating depth. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Topology Matrix.Norms.L2Operator
open private block_widths_param from UV.HeatLinkGraphDepth
local instance relativeChordSharedSoftMeasurable : MeasurableSpace DiracMatrix := borel _
local instance relativeChordSharedSoftBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem continuum_param {Y : Type*} [MeasurableSpace Y] {σ r : Y → ℝ} (hs : Measurable σ)
    (pos : ∀ y,0<σ y) (hr : Measurable r) {m : ℝ} (hm : 0<m) (e : ℝ) (p : OSFourSpace) (u : ConeUnitDirection) :
    Measurable (fun y => continuumPolarization (r y) m (σ y) e u p) := by
  let F := fun k y => relativePolarization m (σ y) e u p k
  have hf : Measurable (Function.uncurry F) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro y
      have h := (relative_chord_polarization_continuous hm (pos y) e u).comp ((continuous_const (y:=p)).prodMk (continuous_id : Continuous (id : OSFourSpace → OSFourSpace)))
      exact h
    intro k
    have block {n : ℕ} (v : Vertex n) := block_widths_param v hm (measurable_const (a:=(0:ℝ))) hs pos k
    let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
    have one := block (transferVertex u 0 (fun _ : Fin 1 => 1) p)
    have two := block (transferVertex u 1 (fun _ : Fin 1 => -1) p)
    have both := block (transferVertex u 0 ![1,-1] p)
    unfold F relativePolarization
    exact (measurable_const (a:=e^2)).mul (Complex.continuous_re.measurable.comp
      ((tr.continuous.measurable.comp both).sub (tr.continuous.measurable.comp (one.mul two))))
  unfold continuumPolarization
  exact (Real.measurable_exp.comp (((measurable_const.mul hr).mul_const ‖p‖).neg)).mul
    ((hf.stronglyMeasurable.comp_measurable measurable_swap).integral_prod_right'.measurable.div_const _)

private theorem response_bound {m : ℝ} (hm : 0<m) (e : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ {σ r : ℝ}, 0<σ → 0≤r → ∀ (u : ConeUnitDirection) p,
      ‖continuumPolarization r m σ e u p‖≤B*(1+(σ^4)⁻¹) := by
  obtain ⟨C,hC,H⟩ := relative_chord_polarization_width_bound hm e
  refine ⟨C/(2*π)^4,by positivity,?_⟩
  intro σ r hs hr u p
  have he : exp (-(2*r*‖p‖))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simp only [continuumPolarization,norm_mul,norm_div,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0≤(2*π)^4)]
  apply (mul_le_of_le_one_left (by positivity) he).trans
  exact (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans (H σ hs u p)) (by positivity)).trans_eq (by ring)

/-- For a shared probability law with positive heat width and finite inverse
fourth moment, the external vector soft limit commutes with the depth
average of the continuum contact and bubble. Both harmonic readout widths
come from the same depth and can be correlated with the heat width. -/
theorem relative_chord_shared_soft_limit {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {σ r : Y → ℝ} (hs : Measurable σ) (hr : Measurable r) (pos : ∀ᵐ y ∂μ,0<σ y)
    (rad : ∀ᵐ y ∂μ,0≤r y) (mom : Integrable (fun y => ((σ y)^4)⁻¹) μ)
    {m : ℝ} (hm : 0<m) (e : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun p => ∫ y,continuumPolarization (r y) m (σ y) e u p ∂μ) (𝓝 0)
      (𝓝 (∫ y,deriv (deriv (continuumLogDensity e m (σ y) u)) 0 ∂μ)) := by
  obtain ⟨B,_,H⟩ := response_bound hm e
  apply tendsto_integral_filter_of_dominated_convergence (fun y => B*(1+((σ y)^4)⁻¹))
  · apply Eventually.of_forall
    intro p
    let s := fun y => if 0<σ y then σ y else 1
    have sm : Measurable s := hs.ite (measurableSet_lt measurable_const hs) measurable_const
    have sp y : 0<s y := by dsimp [s]; split <;> first | assumption | norm_num
    exact (continuum_param sm sp hr hm e p u).aestronglyMeasurable.congr (pos.mono (fun y hy => by simp [s,hy]))
  · exact Eventually.of_forall fun p => (pos.and rad).mono (fun y hy => H hy.1 hy.2 u p)
  · exact ((integrable_const (1:ℝ)).add mom).const_mul B
  · exact pos.mono (fun y hy => relative_chord_continuum_soft_limit hm hy (r y) e u)

/-- Every individual unit test of the shared continuum graph has the
manuscript's radial coefficient as its actual soft limit. -/
theorem relative_chord_shared_unit_response {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {σ r : Y → ℝ} (hs : Measurable σ) (hr : Measurable r) (pos : ∀ᵐ y ∂μ,0<σ y)
    (rad : ∀ᵐ y ∂μ,0≤r y) (mom : Integrable (fun y => ((σ y)^4)⁻¹) μ)
    {m : ℝ} (hm : 0<m) (e : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun p => ∫ y,continuumPolarization (r y) m (σ y) e u p ∂μ) (𝓝 0)
      (𝓝 (sharedSoftResponse μ σ e m)) := by
  have eqn := integral_congr_ae (pos.mono (fun y hy => relative_chord_unit_hessian hm hy e u))
  simpa only [sharedSoftResponse,eqn] using relative_chord_shared_soft_limit hs hr pos rad mom hm e u

/-- A single positive matching mass makes the soft graph vanish for every
unit polarization under the same mass-independent depth law. -/
theorem relative_chord_shared_matching_mass {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {σ r : Y → ℝ} (hs : Measurable σ) (hr : Measurable r) (pos : ∀ᵐ y ∂μ,0<σ y)
    (rad : ∀ᵐ y ∂μ,0≤r y) (mom : Integrable (fun y => ((σ y)^4)⁻¹) μ)
    {e : ℝ} (he : e≠0) :
    ∃ m : ℝ, 0<m ∧ ∀ u : ConeUnitDirection,
      Tendsto (fun p => ∫ y,continuumPolarization (r y) m (σ y) e u p ∂μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨m,hm,hzero⟩ := shared_soft_response_positive_zero hs pos mom he
  exact ⟨m,hm,fun u => hzero ▸ relative_chord_shared_unit_response hs hr pos rad mom hm e u⟩

end UV.RelativeSoft
