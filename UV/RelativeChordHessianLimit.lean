import UV.RelativeChordDifferentiatedLog
import UV.ContinueRelativeSoftDeterminant

/-! The thermodynamic limit of the differentiated ordinary constant-field
logarithm, including identification of its traced zero-field Hessian. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Filter Set Real UV.SectorPlane UV.HeatMaxwell
open scoped Topology
open private riemann_packet from UV.RelativeChordConstantVolume

local instance relativeChordHessianLimitMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance relativeChordHessianLimitBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

private theorem per_volume_sum (f : EuclideanPlaneMomentum → ℝ) (hc : Continuous f)
    {C : ℝ} (hC : 0≤C) (bound : ∀ p,‖f p‖≤C*((1+‖p‖)^6)⁻¹) :
    Tendsto (fun d : ℝ => (∑' k,f (heatSectorCoordinates.symm (boxMomentum d k)))/(2*π/d)^4)
      (𝓝[>] 0) (𝓝 ((∫ p,f p)/(2*π)^4)) := by
  let g := fun q => f (heatSectorCoordinates.symm q)
  have bd q : ‖g q‖≤C*normalPacketWeight q := by
    simpa only [g,normalPacketWeight,LinearIsometryEquiv.norm_map] using bound (heatSectorCoordinates.symm q)
  have lim := (riemann_packet g (hc.comp heatSectorCoordinates.symm.continuous) hC bd).div_const ((2*π)^4)
  have ch := heatSectorCoordinates.measurePreserving.integral_comp heatSectorCoordinates.toHomeomorph.measurableEmbedding g
  simp only [g,LinearIsometryEquiv.symm_apply_apply] at ch
  rw [←ch] at lim
  exact lim.congr' (Eventually.of_forall fun d => by dsimp only [g]; rw [div_pow,div_div_eq_mul_div]; ring)

/-- The thermodynamic limit of the per-volume logarithm of the
positive ordinary constant-field determinant holds at every positive width. -/
theorem relative_chord_all_widths_volume_limit {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e t : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun d => boxLogDensity d e m σ u t) (𝓝[>] 0) (𝓝 (continuumLogDensity e m σ u t)) := by
  obtain ⟨C,hC,bound⟩ := relative_chord_field_derivative_bounds hs hm e u (abs_nonneg t)
  exact per_volume_sum _ (relative_chord_field_derivatives hs hm e t u).2.1 hC (fun p => (bound t p le_rfl).1)

/-- Taking the thermodynamic limit commutes with the first and second
field derivatives of the per-volume logarithm along every unit test at every
real amplitude. The mass and width are fixed and strictly positive. -/
theorem relative_chord_hessian_volume_limit {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e t : ℝ) (u : ConeUnitDirection) :
    Tendsto (fun d => deriv (boxLogDensity d e m σ u) t) (𝓝[>] 0) (𝓝 (deriv (continuumLogDensity e m σ u) t)) ∧
    Tendsto (fun d => deriv (deriv (boxLogDensity d e m σ u)) t) (𝓝[>] 0) (𝓝 (deriv (deriv (continuumLogDensity e m σ u)) t)) := by
  obtain ⟨C,hC,bound⟩ := relative_chord_field_derivative_bounds hs hm e u (abs_nonneg t)
  obtain ⟨_,_,c₁,c₂⟩ := relative_chord_field_derivatives hs hm e t u
  obtain ⟨g₁,g₂,_,_⟩ := relative_chord_continuum_log_derivatives hm hs e t u
  rw [g₁.deriv,g₂.deriv]
  constructor
  · apply (per_volume_sum _ c₁ hC (fun p => (bound t p le_rfl).2.1)).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with d hd using (relative_chord_box_log_derivatives hd hm hs e t u).1.deriv.symm
  · apply (per_volume_sum _ c₂ hC (fun p => (bound t p le_rfl).2.2)).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with d hd using (relative_chord_box_log_derivatives hd hm hs e t u).2.1.deriv.symm

/-- Inversion symmetry and genuine differentiability give zero first
variation for the cutoff-free logarithm, in each box and in the continuum. -/
theorem relative_chord_log_first_zero {d m σ : ℝ} (hd : 0<d) (hm : 0<m) (hs : 0<σ) (e : ℝ) (u : ConeUnitDirection) :
    HasDerivAt (boxLogDensity d e m σ u) 0 0 ∧ HasDerivAt (continuumLogDensity e m σ u) 0 0 := by
  have box {d : ℝ} (hd : 0<d) : HasDerivAt (boxLogDensity d e m σ u) 0 0 := by
    let f := boxLogDensity d e m σ u
    have h : HasDerivAt f (deriv f 0) 0 := (relative_chord_box_log_derivatives hd hm hs e 0 u).1.differentiableAt.hasDerivAt
    have he s : f (-s)=f s := congrArg (·/(2*π/d)^4) (relative_chord_constant_log_even d e m σ u s)
    have hn : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa only [neg_zero] using h
    have h' := hn.comp 0 (hasDerivAt_id (0:ℝ)).neg
    simp only [Function.comp_def,he,mul_neg,mul_one] at h'
    have hz := h.unique h'
    convert h using 1; linarith only [hz]
  have lim := (relative_chord_hessian_volume_limit hm hs e 0 u).1
  have eqn : deriv (continuumLogDensity e m σ u) 0=0 := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht using (box ht).deriv.symm))
  exact ⟨box hd,by simpa only [eqn] using (relative_chord_continuum_log_derivatives hm hs e 0 u).1.differentiableAt.hasDerivAt⟩

/-- The coefficient in the manuscript is one quarter of the trace of
the Hessian of the continuum log density itself in an orthonormal basis. -/
theorem relative_chord_continuum_hessian_trace {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ EuclideanPlaneMomentum) :
    (∑ i,deriv (deriv (continuumLogDensity e m σ (softBasisDirection b i))) 0)/4 = relativeSoftResponse e m σ := by
  have H i := relative_chord_continuum_log_derivatives hm hs e 0 (softBasisDirection b i)
  simp_rw [(H _).2.1.deriv]
  rw [←Finset.sum_div,←integral_finset_sum _ (fun i _ => (H i).2.2.2),div_div]
  simpa only [mul_comm ((2*π)^4)] using constant_field_trace_response b e hm.ne' hs

/-- Starting with the full ordinary finite-volume log determinants and
taking their normalized Hessian trace recovers the same continuum response. -/
theorem relative_chord_box_hessian_trace_limit {m σ : ℝ} (hm : 0<m) (hs : 0<σ) (e : ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ EuclideanPlaneMomentum) :
    Tendsto (fun d => (∑ i,deriv (deriv (boxLogDensity d e m σ (softBasisDirection b i))) 0)/4)
      (𝓝[>] 0) (𝓝 (relativeSoftResponse e m σ)) := by
  rw [←relative_chord_continuum_hessian_trace hm hs e b]
  exact (tendsto_finset_sum _ (fun i _ => (relative_chord_hessian_volume_limit hm hs e 0 (softBasisDirection b i)).2)).div_const 4

end UV.RelativeSoft
