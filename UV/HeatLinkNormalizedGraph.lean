import UV.HeatLinkGraphDepth
import UV.ChargedPositiveLowest
import UV.ChargedFriedrichsInverse

/-! The single positive free normalization, and its application to a
constructed strictly positive lowest mode on the quartic charged chart. -/

noncomputable section
open MeasureTheory Real Set Filter UV.HeatLinkDeterminant UV.HeatLinkGround
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal
namespace UV.HeatLinkMarks

def vacuumMeasure (b : NormalReciprocalBasis) (m α : ℝ) (u : ℝ → ℝ) : Measure ℝ :=
  radialMeasure.withDensity (fun r => ENNReal.ofReal (tiltedDensity b m α 0 u r))

def commonLaw (b : NormalReciprocalBasis) (m α : ℝ) (u : ℝ → ℝ) : Measure ℝ :=
  let μ := vacuumMeasure b m α u
  (μ univ)⁻¹ • μ

theorem positive_normalization (b : NormalReciprocalBasis) (m α : ℝ) {u : ℝ → ℝ}
    (hu : ∀ r∈Ioo (0:ℝ) 1, 0<u r) (hi : Integrable (tiltedDensity b m α 0 u) radialMeasure) :
    let F := tiltedDensity b m α 0 u
    0<(∫ r, F r ∂radialMeasure) ∧ (vacuumMeasure b m α u) univ = ENNReal.ofReal (∫ r,F r ∂radialMeasure) ∧
    IsProbabilityMeasure (commonLaw b m α u) := by
  let F := tiltedDensity b m α 0 u
  have hpos (r : ℝ) : 0≤F r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hZ : 0<∫ r, F r ∂radialMeasure := by
    apply (integral_pos_iff_support_of_nonneg hpos hi).mpr
    have hsub : Ioo (0:ℝ) 1 ⊆ Function.support F :=
      fun r hr => (mul_pos (sq_pos_of_pos (hu r hr)) (exp_pos _)).ne'
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [radial_measure_eq_open,Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo]
    norm_num
  have hmass : (vacuumMeasure b m α u) univ = ENNReal.ofReal (∫ r,F r ∂radialMeasure) := by
    rw [vacuumMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)).symm
  refine ⟨hZ,hmass,⟨?_⟩⟩
  change ((vacuumMeasure b m α u) univ)⁻¹ * (vacuumMeasure b m α u) univ=1
  rw [hmass]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top

theorem common_law_integral (b : NormalReciprocalBasis) (m α : ℝ) (u : ℝ → ℝ)
    (hi : Integrable (tiltedDensity b m α 0 u) radialMeasure) (hu : ∀ r∈Ioo (0:ℝ) 1, 0<u r)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    let F := tiltedDensity b m α 0 u
    (∫ r, f r ∂commonLaw b m α u) = (∫ r,F r ∂radialMeasure)⁻¹ • (∫ r,F r • f r ∂radialMeasure) := by
  have H := positive_normalization b m α hu hi
  have hf (r : ℝ) : 0≤tiltedDensity b m α 0 u r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  rw [commonLaw,integral_smul_measure,H.2.1,ENNReal.toReal_inv,ENNReal.toReal_ofReal H.1.le]
  rw [vacuumMeasure,integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf _)]

theorem normalized_graph {G b} (R : Routing G b) {m α d q E : ℝ}
    (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) (h : 2*α<d-1) :
    IsProbabilityMeasure (commonLaw b m α u) ∧
    Integrable (fun r => graphMass R m (sqrt (r^α)) r) (commonLaw b m α u) := by
  have hi := (free_normalization_threshold b hm hα hd hq u g huc hz hp hu hg).1.mpr h
  have H := positive_normalization b m α hp hi
  have hA := div_pos hq (sub_pos.mpr hd)
  have hF := (shared_depth_graph R hm hα hd hq u g huc hz hp hu hg h hA (by
    rw [div_lt_div_iff_of_pos_right (sub_pos.mpr hd)]; linarith)).1
  refine ⟨H.2.2,Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (H.2.1 ▸ (ENNReal.ofReal_pos.mpr H.1).ne'))⟩
  apply (integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  have hnn (r : ℝ) : 0≤tiltedDensity b m α 0 u r := mul_nonneg (sq_nonneg _) (exp_pos _).le
  simpa only [ENNReal.toReal_ofReal (hnn _),smul_eq_mul] using hF

/-- There is no ground-profile assumption in this quartic specialization.
For each signed nonzero angular charge the eigenvalue is the reciprocal
norm of the same Green operator that inverts the Friedrichs form. -/
theorem quartic_ground_graphs (J : UV.ChargedBridge.AngularCharge) (b : NormalReciprocalBasis)
    {m α : ℝ} (hm : 0<m) (hα : 0<α) (h : 2*α<3) :
    let c := UV.ChargedBridge.angularScale J
    let E := ‖UV.CollarEigenmode.greenOperator (UV.ChargedBridge.angularScale_pos J)‖⁻¹
    ∃ u g : ℝ → ℝ, UV.CollarEigenmode.NormalizedDirichletMode (3*c) E u g ∧
      (∀ E' v g', UV.CollarEigenmode.NormalizedDirichletMode (3*c) E' v g' → E≤E') ∧
      (∀ r∈Ioo (0:ℝ) 1, 0<u r) ∧ IsProbabilityMeasure (commonLaw b m α u) ∧
      ∀ (G : Shape) (R : Routing G b), Integrable (fun r => graphMass R m (sqrt (r^α)) r) (commonLaw b m α u) := by
  let c := UV.ChargedBridge.angularScale J
  have hc := UV.ChargedBridge.angularScale_pos J
  obtain ⟨u,g,hm0,hpos⟩ := UV.CollarEigenmode.lowest_positive_mode hc
  have hpot (r : ℝ) : potential 4 (3*c) r = UV.CollarEigenmode.potential (3*c) r := by
    unfold potential UV.CollarEigenmode.potential
    norm_num only [rpow_ofNat]
    ring
  have hd : (1:ℝ)<4 := by norm_num
  have hgap : 2*α<4-1 := by linarith
  have hq : 0<3*c := mul_pos (by norm_num) hc
  have h₂ (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) := hpot r ▸ hm0.second r hr
  have hi := (free_normalization_threshold b hm hα hd hq u g hm0.cont hm0.zero hpos hm0.first h₂).1.mpr hgap
  refine ⟨u,g,hm0,(UV.CollarEigenmode.lowest_classical_mode hc).2,hpos,
    (positive_normalization b m α hpos hi).2.2,fun G R => ?_⟩
  exact (normalized_graph R hm hα hd hq u g hm0.cont hm0.zero hpos hm0.first h₂ hgap).2

end UV.HeatLinkMarks
