import UV.ContinueOrderedCurrentTransverse

/-! Every integrated momentum-space line equals its real Gaussian covariance,
including its Fourier normalization and its original complex numerator. -/

noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

theorem pulse_opposite (P : OrderedTwoBandPath) (j : ℕ) (ω : ℝ) :
    P.pulse j (-ω) = conj (P.pulse j ω) := by
  have hc (t : ℝ) : Complex.exp (Complex.I*((-ω:ℝ):ℂ)*(t:ℂ)) =
      conj (Complex.exp (Complex.I*(ω:ℂ)*(t:ℂ))) := by
    rw [← Complex.exp_conj]
    simp
  simp only [pulse,intervalIntegral,hc,integral_conj,map_sub]

theorem density_opposite (P : OrderedTwoBandPath) (ω : ℝ) (p : Spatial) :
    P.density (-ω) (-p) = conj (P.density ω p) := by
  simp only [density,spatialWave,inner_neg_left,Complex.ofReal_neg,P.pulse_opposite,
    map_sum,map_mul,←Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul]

private theorem projector_even (i j : Fin 3) (p : Spatial) :
    orderedSpatialProjector i j (-p) = orderedSpatialProjector i j p := by
  simp [orderedSpatialProjector,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,neg_div,sub_eq_add_neg]

theorem sewn_opposite (kind : OrderedPhotonKind) (a : ℝ) (P R : OrderedTwoBandPath) (z : ℝ × Spatial) :
    kind.sewn a P R (-z) = conj (kind.sewn a P R z) := by
  cases kind <;> simp only [OrderedPhotonKind.sewn,Prod.fst_neg,Prod.snd_neg,neg_neg,neg_sq,norm_neg,
    orderedTransverseNumerator,projector_even,map_mul,map_sum,Complex.conj_ofReal,
    ←spatial_current_opposite,←density_opposite,neg_neg]

def photonCovariance (kind : OrderedPhotonKind) (a : ℝ) (P R : OrderedTwoBandPath) : ℝ :=
  match kind with
  | .transverse => transverseCovariance a P R
  | .coulomb => coulombCovariance a P R

theorem photon_sewn_integrable (kind : OrderedPhotonKind) (P R : OrderedTwoBandPath) {a : ℝ} (ha : 0 < a) :
    Integrable (kind.sewn a P R) := by
  cases kind with
  | transverse => exact P.transverse_sewn_integrable R ha
  | coulomb =>
    apply ((ordered_envelopes_integrable ha).2.const_mul
        (OrderedPhotonKind.coulomb.pathCost P*OrderedPhotonKind.coulomb.pathCost R)).mono'
      (OrderedPhotonKind.coulomb.measurable_sewn a P R).aestronglyMeasurable
    apply ae_of_all
    intro p
    simpa only [OrderedPhotonKind.envelope,orderedPhotonChart.apply_symm_apply] using
      OrderedPhotonKind.coulomb.sewn_bound a P R (orderedPhotonChart.symm p)

theorem photon_frequency_covariance (kind : OrderedPhotonKind) (P R : OrderedTwoBandPath)
    {a : ℝ} (ha : 0 < a) :
    (photonCovariance kind a P R : ℂ) = (((2*Real.pi)^(-4:ℤ):ℝ):ℂ) * ∫ z, kind.sewn a P R z := by
  have hr : conj (∫ z, kind.sewn a P R z) = ∫ z, kind.sewn a P R z := by
    rw [←integral_conj]
    simp_rw [←sewn_opposite]
    letI : (volume : Measure (ℝ × Spatial)).IsNegInvariant := ⟨by
      have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure Spatial))
      exact hp.map_eq⟩
    exact integral_neg_eq_self (kind.sewn a P R) volume
  have h : photonCovariance kind a P R = (2*Real.pi)^(-4:ℤ)*(∫ z, kind.sewn a P R z).re := by
    cases kind with
    | transverse => exact congrArg ((2*Real.pi)^(-4:ℤ)*·) (integral_re (P.transverse_sewn_integrable R ha))
    | coulomb => exact P.coulomb_frequency_covariance R ha
  rw [h,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp hr]

end UV.SectorPlane.OrderedTwoBandPath
