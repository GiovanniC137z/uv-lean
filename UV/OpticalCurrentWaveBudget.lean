import UV.OpticalCurrentWave

/-! Whole relative-momentum trace of the unprojected current vector.
The calibrated heat-volume moment controls the total Parseval mass,
including the orthogonal remainder of the normal radial spectrum. -/
noncomputable section
namespace UV.OpticalCurrentCone
open MeasureTheory Real Set UV.SectorPlane UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped InnerProductSpace Topology ENNReal
open private mark_gaussian from UV.OpticalCurrentAtom
open private linkVec link_meas link_bound from UV.OpticalCurrentWave

abbrev incomingRadialLaw := radialOverlap neutralProfile neutralProfile

private theorem incoming_budget {κ : ℝ} (hκ : 0<κ) :
    IsFiniteMeasure incomingRadialLaw ∧
      Integrable (fun r => orderedHopGaussianMass (calibratedWidth κ r/2)) incomingRadialLaw := by
  obtain ⟨hm,hp,⟨C,hc⟩,hi,_⟩ := neutral_profile_normalized
  obtain ⟨f,_,m⟩ := calibrated_overlap hm hm (fun r hr => ⟨hp r hr,hp r hr⟩) hc hi hκ
  exact ⟨f,m⟩

theorem currentVector_norm_mass {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3) :
    ‖currentVector hκ v u P k i‖^2 = ∫ r,(currentRow κ v u P k r i)^2 ∂incomingRadialLaw := by
  let x := currentVector hκ v u P k i
  have hco := MemLp.coeFn_toLp (currentCoordinate_memLp hκ v u P k i)
  have hr := radial_norm x _ hco
  change (∫ r, currentCoordinate κ v u P k i r ^ 2 ∂radialMeasure) = ‖x‖^2 at hr
  unfold incomingRadialLaw radialOverlap
  rw [←hr,radial_measure_eq_open,integral_withDensity_eq_integral_toReal_smul₀ (μ:=interior) (f:=fun r => ENNReal.ofReal (r^4*neutralProfile r*neutralProfile r))
    (((measurable_id.pow_const 4).mul neutral_profile_normalized.1 |>.mul neutral_profile_normalized.1).ennreal_ofReal.aemeasurable)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with r
  have h : 0≤r^4*neutralProfile r*neutralProfile r := by nlinarith only [mul_nonneg (by positivity : 0≤r^4) (sq_nonneg (neutralProfile r))]
  simp only [currentCoordinate,ENNReal.toReal_ofReal h,smul_eq_mul]
  ring

theorem currentVector_norm_meas {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P : Three) (i : Fin 3) :
    Measurable (fun k => ‖currentVector hκ v u P k i‖^2) := by
  letI : IsFiniteMeasure incomingRadialLaw := (incoming_budget hκ).1
  simp only [currentVector_norm_mass]
  exact (((EuclideanSpace.proj i : Three →L[ℝ] ℝ).measurable.comp (currentRow_meas κ v u P)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem currentVector_momentum_budget {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P : Three) (i : Fin 3)
    {X : Type*} [MeasurableSpace X] (η : Measure X) [SFinite η] (p : X → Three) (hp : Measurable p)
    (joint : Integrable (fun w : (ℝ×ℝ)×X => exp (-(calibratedWidth κ w.1.1/2)*‖p w.2+w.1.2 • P‖^2))
      ((incomingRadialLaw.prod chord).prod η)) : Integrable (fun k => ‖currentVector hκ v u P (p k) i‖^2) η := by
  letI : IsFiniteMeasure incomingRadialLaw := (incoming_budget hκ).1
  let G := fun (k : X) (r s : ℝ) => exp (-(calibratedWidth κ r/2)*‖p k+s • P‖^2)
  let C := (|v| *3)*(|v| *5)
  have gmeas (k : X) : Measurable (fun z : ℝ×ℝ => G k z.1 z.2) := by dsimp [G]; have ht := width_measurable κ; fun_prop
  have gpos (k : X) (r s : ℝ) : 0 < G k r s := exp_pos _
  have gs (k : X) (r s : ℝ) : G k r s ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (width_pos hκ r)).le) (sq_nonneg _))
  have big (k : X) : Integrable (fun z : ℝ×ℝ => G k z.1 z.2) (incomingRadialLaw.prod chord) :=
    (integrable_const (1:ℝ)).mono' (gmeas k).aestronglyMeasurable (.of_forall fun z =>
      (Real.norm_of_nonneg (gpos k z.1 z.2).le).trans_le (gs k z.1 z.2))
  have bound (k : X) (r : ℝ) : (currentRow κ v u P (p k) r i)^2 ≤ C*(∫ s,G k r s ∂chord) := by
    have m := (gmeas k).comp ((measurable_const (a:=r)).prodMk measurable_id)
    have ig : Integrable (G k r) chord := (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
      (.of_forall fun s => (Real.norm_of_nonneg (gpos k r s).le).trans_le (gs k r s))
    have hrow : ‖currentRow κ v u P (p k) r‖ ≤ (|v| *5)*(∫ s,G k r s ∂chord) := by
      rw [←integral_const_mul]
      apply norm_integral_le_of_norm_le (ig.const_mul _)
      filter_upwards with s
      rw [linkVec,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      have flat : exp (-(sqrt (calibratedWidth κ r)*‖P‖)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) (norm_nonneg P)))
      exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) flat)
        (mark_gaussian (width_pos hκ r).le u _) (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [G]; ring)
    have hi := PiLp.norm_apply_le (currentRow κ v u P (p k) r) i
    have bd := mul_le_mul (hi.trans (currentRow_bound hκ v _ _ _ _)) (hi.trans hrow) (norm_nonneg _) (by positivity)
    simpa only [←sq,Real.norm_eq_abs,sq_abs,mul_assoc,C] using bd
  apply (joint.integral_prod_right.const_mul C).mono' ((currentVector_norm_meas hκ v u P i).comp hp).aestronglyMeasurable
  filter_upwards with k
  change ‖‖currentVector hκ v u P (p k) i‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _),currentVector_norm_mass]
  change _ ≤ C * ∫ z : ℝ×ℝ,G k z.1 z.2 ∂(incomingRadialLaw.prod chord)
  rw [integral_prod _ (big k), ←integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((big k).integral_prod_left.const_mul _) (.of_forall (bound k))

theorem full_current_trace_finite {κ L : ℝ} (hκ : 0<κ) (hL : 0<L) (v : ℝ)
    (u : UnitVector Three) (P : Three) (i : Fin 3) :
    Integrable (fun k => ‖currentVector hκ v u P k i‖^2) ∧
    Summable (fun n => ‖currentVector hκ v u P (orderedTorusMomentum (fun _ => 2*π/L) n) i‖^2) := by
  obtain ⟨f,m⟩ := incoming_budget hκ
  letI := f
  constructor
  · exact currentVector_momentum_budget hκ v u P i volume id measurable_id
      (continuum_gaussian_budget _ (width_measurable _) (width_pos hκ) m P)
  · have h := currentVector_momentum_budget hκ v u P i Measure.count _ (measurable_of_countable _)
      (box_gaussian_budget _ hκ (width_measurable _) (width_pos hκ) (width_upper hκ) m
        (fun _ => 2*π/L) (by intro j; positivity) P)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp h

end UV.OpticalCurrentCone
