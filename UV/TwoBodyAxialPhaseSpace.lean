import UV.TwoBodyEnergyGeometry
import UV.TwoDimensionalRadialMeasure

/-! The actual two-particle on-shell energy measure in an axial frame. Its
pushforward density is derived from transverse polar coordinates, the energy
Jacobian and the exact allowed longitudinal interval. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

abbrev TwoBodyAxialMomentum := ℝ × EuclideanSpace ℝ (Fin 2)

def twoBodyAxialWeight (m p : ℝ) (q : TwoBodyAxialMomentum) : ℝ :=
  1 / (4 * sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2 + m ^ 2) *
    sqrt ((p - q.1) ^ 2 + ‖q.2‖ ^ 2 + m ^ 2))

def twoBodyAxialTotalEnergy (m p : ℝ) (q : TwoBodyAxialMomentum) : ℝ :=
  twoBodyAxialEnergy m p q.1 (‖q.2‖ ^ 2)

def twoBodyAxialEnergyMeasure (m p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) •
    ((volume : Measure TwoBodyAxialMomentum).withDensity (fun q => ENNReal.ofReal (twoBodyAxialWeight m p q))).map
      (twoBodyAxialTotalEnergy m p)

def twoBodyPhaseDensity (m p E : ℝ) : ℝ :=
  if 0 < E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2 then twoBodyBeta m (E ^ 2 - p ^ 2) / (8 * Real.pi)
  else 0

theorem twoBodyAxialTotalEnergy_continuous (m p : ℝ) : Continuous (twoBodyAxialTotalEnergy m p) := by
  unfold twoBodyAxialTotalEnergy twoBodyAxialEnergy
  fun_prop

theorem twoBodyAxialWeight_measurable (m p : ℝ) : Measurable (twoBodyAxialWeight m p) := by
  unfold twoBodyAxialWeight
  fun_prop

theorem twoBodyPhaseDensity_measurable (m p : ℝ) : Measurable (twoBodyPhaseDensity m p) := by
  unfold twoBodyPhaseDensity twoBodyBeta
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (measurable_const : Measurable (fun _E : ℝ => 4 * m ^ 2))
        (by fun_prop : Measurable (fun E : ℝ => E ^ 2 - p ^ 2)))
  · fun_prop
  · fun_prop

theorem twoBodyAxial_allowed_volume (m p E : ℝ) :
    volume {z : ℝ | twoBodyAxialEnergy m p z 0 < E} =
      if 0 < E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2
      then ENNReal.ofReal (E * twoBodyBeta m (E ^ 2 - p ^ 2)) else 0 := by
  by_cases hg : 0 < E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2
  · rw [if_pos hg]
    have hs : {z : ℝ | twoBodyAxialEnergy m p z 0 < E} =
        Ioo (p / 2 - E * twoBodyBeta m (E ^ 2 - p ^ 2) / 2)
          (p / 2 + E * twoBodyBeta m (E ^ 2 - p ^ 2) / 2) := by
      ext z
      simp only [mem_setOf_eq, twoBodyAxialEnergy_threshold_iff hg.1 hg.2, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hs, Real.volume_Ioo]
    congr 1
    ring
  · rw [if_neg hg]
    have he : {z : ℝ | twoBodyAxialEnergy m p z 0 < E} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hg (twoBodyAxialEnergy_above_threshold m p z E hz)
    rw [he, measure_empty]

theorem twoBody_z_energy_integral (m p : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : ℝ, ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (1 / (4 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))) *
        F (twoBodyAxialEnergy m p z t)) =
    ∫⁻ E : ℝ, (ENNReal.ofReal (1 / (2 * E)) * F E) *
      volume {z : ℝ | twoBodyAxialEnergy m p z 0 < E} := by
  simp_rw [twoBody_transverse_energy_substitution]
  have he (z : ℝ) :
      (∫⁻ E : ℝ in Ioi (twoBodyAxialEnergy m p z 0), ENNReal.ofReal (1 / (2 * E)) * F E) =
      ∫⁻ E : ℝ, if twoBodyAxialEnergy m p z 0 < E then ENNReal.ofReal (1 / (2 * E)) * F E else 0 := by
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro E
    have hset : MeasurableSet {z : ℝ | twoBodyAxialEnergy m p z 0 < E} := by
      apply measurableSet_lt _ measurable_const
      unfold twoBodyAxialEnergy
      fun_prop
    change (∫⁻ z : ℝ, ({z : ℝ | twoBodyAxialEnergy m p z 0 < E}).indicator
      (fun _ => ENNReal.ofReal (1 / (2 * E)) * F E) z) = _
    rw [lintegral_indicator hset, lintegral_const]
    simp only [Measure.restrict_apply_univ]
  · apply Measurable.aemeasurable
    apply Measurable.ite
    · apply measurableSet_lt _ measurable_snd
      unfold twoBodyAxialEnergy
      fun_prop
    · exact (by fun_prop : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal (1 / (2 * x.2)))).mul
        (hF.comp measurable_snd)
    · exact measurable_const

theorem twoBody_density_factor (m p E : ℝ) :
    ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹) * ENNReal.ofReal Real.pi *
      (ENNReal.ofReal (1 / (2 * E)) * volume {z : ℝ | twoBodyAxialEnergy m p z 0 < E}) =
      ENNReal.ofReal (twoBodyPhaseDensity m p E) := by
  rw [twoBodyAxial_allowed_volume]
  by_cases hg : 0 < E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2
  · have hE : 0 < E := hg.1
    rw [if_pos hg, twoBodyPhaseDensity, if_pos hg]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * E)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ * Real.pi)]
    congr 1
    field_simp [hE.ne']
    ring
  · simp only [if_neg hg, mul_zero, twoBodyPhaseDensity, ENNReal.ofReal_zero]

theorem twoBodyAxialEnergyMeasure_lintegral (m p : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ E : ℝ, F E ∂twoBodyAxialEnergyMeasure m p) =
      ∫⁻ E : ℝ, ENNReal.ofReal (twoBodyPhaseDensity m p E) * F E := by
  rw [twoBodyAxialEnergyMeasure, lintegral_smul_measure,
    lintegral_map hF (twoBodyAxialTotalEnergy_continuous m p).measurable]
  simp only [smul_eq_mul]
  have hw := lintegral_withDensity_eq_lintegral_mul volume
    (twoBodyAxialWeight_measurable m p).ennreal_ofReal
    (hF.comp (twoBodyAxialTotalEnergy_continuous m p).measurable)
  simp only [Function.comp_def, Pi.mul_apply] at hw
  rw [hw, Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2)), lintegral_prod _ (by
    exact ((twoBodyAxialWeight_measurable m p).ennreal_ofReal.mul
      (hF.comp (twoBodyAxialTotalEnergy_continuous m p).measurable)).aemeasurable)]
  have hr (z : ℝ) :
      (∫⁻ y : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (twoBodyAxialWeight m p (z, y)) *
        F (twoBodyAxialTotalEnergy m p (z, y))) =
      ENNReal.ofReal Real.pi * ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
        (1 / (4 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))) *
          F (twoBodyAxialEnergy m p z t) := by
    unfold twoBodyAxialWeight twoBodyAxialTotalEnergy
    apply nonnegative_radial_norm_sq_two (fun t : ℝ => ENNReal.ofReal
      (1 / (4 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))) *
        F (twoBodyAxialEnergy m p z t))
    exact (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal
      (1 / (4 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))))).mul
      (hF.comp (twoBodyAxialEnergy_continuous m p z).measurable)
  simp_rw [hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, twoBody_z_energy_integral m p F hF]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro E
  rw [← twoBody_density_factor m p E]
  ac_rfl

theorem twoBodyAxialEnergyMeasure_density (m p : ℝ) :
    twoBodyAxialEnergyMeasure m p = volume.withDensity (fun E => ENNReal.ofReal (twoBodyPhaseDensity m p E)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [twoBodyAxialEnergyMeasure_lintegral m p F hF,
    lintegral_withDensity_eq_lintegral_mul _ (twoBodyPhaseDensity_measurable m p).ennreal_ofReal hF]
  rfl

end UV
