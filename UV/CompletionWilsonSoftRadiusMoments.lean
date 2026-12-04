import UV.CompletionWilsonSoftRadiusBudgets

/-! Actual physical-radius interval moments under one common return.

The interval variance comes from the constructed Hilbert feature.
Its fixed-radius bound is proportional to the inverse square root of
the original common depth, whose complete inverse-moment law is
already established. Geometry and spatial positions may be correlated;
only that depth marginal is used. This supplies the spatial moments
required by the nonlinear measured source for almost every sample.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset Real Filter Set
open scoped Topology ENNReal NNReal
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open private UV.WilsonCharge.rearrange from UV.WilsonPhotonSpatialMarks

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

def softRadiusVariance {R : ℝ} (hR : 1 ≤ R) (t : IntervalSlot) : ℝ≥0 :=
  ⟨‖softRadiusPhotonFeature hR t‖ ^ 2, sq_nonneg _⟩

theorem soft_form_scalar_gaussian (v : PhotonHilbert) :
    ((formCovariance PhotonHilbert).law (fun _ : Unit => v)).map (fun x => x ()) =
      gaussianReal 0 ⟨‖v‖ ^ 2, sq_nonneg _⟩ := by
  let P := (formCovariance PhotonHilbert).law (fun _ : Unit => v)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real, integral_map
    ((measurable_pi_apply ()).aemeasurable : AEMeasurable (fun x : Unit → ℝ => x ()) P) (by fun_prop),
    charFun_gaussianReal]
  have h := MarkedPhoton.projectionLaw_characteristic _
    ((formCovariance PhotonHilbert).pos (fun _ : Unit => v)) (fun _ : Unit => u)
  have hc : (∫ x : Unit → ℝ, Complex.exp ((u : ℂ) * (x () : ℂ) * Complex.I) ∂P) =
      Complex.exp (-((u * (‖v‖ ^ 2 * u) : ℝ) : ℂ) / 2) := by
    simpa only [P, OSPositiveCovariance.law, MarkedPhoton.photonCharacteristic, formCovariance, dotProduct, mulVec,
      Fintype.sum_unique, real_inner_self_eq_norm_sq, Complex.ofReal_mul] using h
  rw [hc]
  congr 1
  simp only [NNReal.coe_mk, Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem soft_radius_interval_gaussian {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure PhotonSample} {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (t : IntervalSlot) :
    MeasurePreserving (Z t) ν (gaussianReal 0 (softRadiusVariance hR t)) := by
  have mZ : Measurable (Z t) := hZ.comp (measurable_const.prodMk measurable_id)
  have mV : Measurable (fun (z : PhotonSample) (_ : Unit) => Z t z) :=
    measurable_pi_lambda _ fun _ => mZ
  have same : (fun (z : PhotonSample) (_ : Unit) => Z t z) =ᵐ[ν]
      (fun z => z ∘ (fun _ : Unit => softRadiusPhotonFeature hR t)) :=
    (field.2 t).mono fun z hz => funext fun _ => hz
  have marg : ν.map (fun (z : PhotonSample) (_ : Unit) => Z t z) =
      (formCovariance PhotonHilbert).law (fun _ : Unit => softRadiusPhotonFeature hR t) := by
    rw [Measure.map_congr same, osPositiveGaussian_projection _ _ field.1]
  refine ⟨mZ, ?_⟩
  calc
    ν.map (Z t) = (ν.map (fun (z : PhotonSample) (_ : Unit) => Z t z)).map
        (fun x => x ()) := by rw [Measure.map_map (measurable_pi_apply ()) mV]; rfl
    _ = _ := by rw [marg]; exact soft_form_scalar_gaussian _

theorem soft_radius_interval_std_moment {S : Type*} [MeasurableSpace S]
    {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d) {μ : Measure S}
    (L : S → VisitDepth) (depth : MeasurePreserving L μ (normalizedReturn d))
    (t : S → IntervalSlot) (mt : Measurable t) (same : ∀ y, (t y).2.1 = L y)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => (√(softRadiusVariance hR (t y) : ℝ)) ^ s) μ := by
  let C := 16 * R ^ 5 * (8 * 312 * (1 + |wilsonAxisSum|))
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have vm : Measurable (fun y => ‖softRadiusPhotonFeature hR (t y)‖ ^ 2) :=
    ((soft_radius_photon_feature_strong hR).comp_measurable mt).norm.measurable.pow_const 2
  have hi := (depth.integrable_comp_of_integrable
    (normalized_depth_integrable hd (-s / 4))).const_mul (C ^ (s / 2))
  apply hi.mono' ((continuous_sqrt.measurable.comp vm).pow_const s).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  let v := (softRadiusVariance hR (t y) : ℝ)
  have hv : 0 ≤ v := (softRadiusVariance hR _).coe_nonneg
  have hL : 0 ≤ (L y : ℝ) := (L y).2.le
  change ‖(√v) ^ s‖ ≤ C ^ (s / 2) * (L y : ℝ) ^ (-s / 4)
  rw [Real.norm_of_nonneg (rpow_nonneg (sqrt_nonneg _) _), sqrt_eq_rpow, ← rpow_mul hv]
  have bound : v ≤ C / √(L y : ℝ) := by
    simpa only [softRadiusVariance, NNReal.coe_mk, intervalVarianceCap, same, C,
      mul_div_assoc] using soft_radius_interval_variance_original_depth hR (t y)
  rw [show (1 / (2 : ℝ)) * s = s / 2 by ring]
  apply (rpow_le_rpow hv bound (by positivity : 0 ≤ s / 2)).trans_eq
  rw [div_rpow hC (sqrt_nonneg _) _, sqrt_eq_rpow, ← rpow_mul hL,
    div_eq_mul_inv, ← rpow_neg hL]
  congr 2
  ring

/-- All finite spatial powers of the same radius-R Gaussian interval
are integrable after its common-depth mixture. -/
theorem soft_radius_interval_moments {S : Type*} [MeasurableSpace S]
    {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d) {μ : Measure S}
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (L : S → VisitDepth) (depth : MeasurePreserving L μ (normalizedReturn d))
    (t : S → IntervalSlot) (mt : Measurable t) (same : ∀ y, (t y).2.1 = L y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    MemLp (fun z : S × PhotonSample => |Z (t z.1) z.2| ^ n) p (μ.prod ν) := by
  have mX := hZ.comp ((mt.comp measurable_fst).prodMk measurable_snd)
  apply mixed_interval_moments mX (fun y => softRadiusVariance hR (t y))
    (.of_forall fun y => soft_radius_interval_gaussian hR field hZ (t y)) hp _ n
  intro k
  exact soft_radius_interval_std_moment hR hd L depth t mt same (by positivity)

def softRadiusPreparedSlot (R : ℝ) (j : Fin 4) (b : Bool)
    (q : WilsonGeometry × Torus) : IntervalSlot := softRadiusOrientedSlot R q.1 (j, b, q.2)

theorem soft_radius_prepared_slot_measurable (R : ℝ) (j : Fin 4) (b : Bool) :
    Measurable (softRadiusPreparedSlot R j b) := by
  have hl : Measurable (fun q : WilsonGeometry × Torus => q.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.snd
  apply measurable_const.prodMk
  apply measurable_fst.fst.prodMk
  apply hl.prodMk
  cases b
  · exact measurable_snd.sub ((axis_measurable j).comp
      ((measurable_subtype_coe.comp hl).div_const R))
  · exact measurable_snd

def softRadiusPreparedInterval (R : ℝ) (Z : IntervalSlot → PhotonSample → ℝ)
    (y : PreparedSample) (j : Fin 4) (b : Bool) (x : Torus) : ℝ :=
  portSign b * Z (softRadiusPreparedSlot R j b (y.1, x)) y.2

theorem soft_radius_prepared_interval_measurable (R : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (j : Fin 4) (b : Bool) :
    Measurable (fun q : PreparedSample × Torus =>
      softRadiusPreparedInterval R Z q.1 j b q.2) :=
  (hZ.comp (((soft_radius_prepared_slot_measurable R j b).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)).const_mul _

/-- One full-probability event supplies all spatial powers required
by the actual nonlinear physical-radius source, for every signed link. -/
theorem soft_radius_prepared_spatial_moments {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    let μ := ((normalizedReturn d).prod η).prod ν
    (∀ j b (n : ℕ), MemLp (fun q : PreparedSample × Torus =>
      |softRadiusPreparedInterval R Z q.1 j b q.2| ^ n) 2 (μ.prod Mtorus)) ∧
      ∀ᵐ y ∂μ, ∀ j b (n : ℕ),
        MemLp (fun x => |softRadiusPreparedInterval R Z y j b x| ^ n) 2 Mtorus := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  intro μ
  have dp : MeasurePreserving (fun q : WilsonGeometry × Torus => q.1.1)
      (ρ.prod Mtorus) (normalizedReturn d) := measurePreserving_fst.comp measurePreserving_fst
  have joint (j : Fin 4) (b : Bool) (n : ℕ) :
      MemLp (fun q : PreparedSample × Torus =>
        |softRadiusPreparedInterval R Z q.1 j b q.2| ^ n) 2 (μ.prod Mtorus) := by
    have m := soft_radius_interval_moments hR hd field hZ _ dp
      (softRadiusPreparedSlot R j b) (soft_radius_prepared_slot_measurable R j b)
      (fun _ => rfl) (p := 2) (by norm_num) n
    apply (m.comp_measurePreserving (UV.WilsonCharge.rearrange ρ ν)).ae_eq
    exact .of_forall fun q => by
      cases b <;> simp [softRadiusPreparedInterval, portSign]
  refine ⟨joint, ae_all_iff.mpr fun j => ae_all_iff.mpr fun b => ae_all_iff.mpr fun n => ?_⟩
  have sq := (joint j b n).integrable_sq
  filter_upwards [sq.prod_right_ae] with y hy
  have my : Measurable (fun x => |softRadiusPreparedInterval R Z y j b x| ^ n) :=
    (((soft_radius_prepared_interval_measurable R hZ j b).comp
      (measurable_const.prodMk measurable_id)).abs).pow_const n
  exact (memLp_two_iff_integrable_sq my.aestronglyMeasurable).mpr hy

end UV.WilsonSoft
