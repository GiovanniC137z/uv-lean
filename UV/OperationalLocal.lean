import UV.ScalarWeakDistribution
import UV.ExtendShellMeasureNormalization

/-! The normalized physical mass-shell measure is locally finite through the massless cone. Its transported version retains this property. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


theorem Plane.positive_locally_finite (d : Plane E) (m : ℝ) :
    IsFiniteMeasureOnCompacts (d.positiveShellMeasure m) := by
  constructor
  intro s hs
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isBounded
  have h : d.physicalShellPoint m ⁻¹' s ⊆ Metric.closedBall (0 : Spatial) R := by
    intro p hp
    have h := hR hp
    rw [Metric.mem_closedBall,dist_zero_right] at h ⊢
    exact (le_max_right _ _).trans h
  let B : ℝ := ((2*π)^3*2)⁻¹
  let w := fun p : Spatial => (((2*π)^3*(2*shellFrequency m p))⁻¹)
  have hκ : Continuous (shellFrequency m) :=
    Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
  have hw : Measurable w := (measurable_const.mul (measurable_const.mul hκ.measurable)).inv
  have hi : IntegrableOn w (Metric.closedBall (0 : Spatial) R) := by
    apply ((integrableOn_inv_norm_closedBall_spatial R).const_mul B).mono' hw.aestronglyMeasurable
    have h0 : ∀ᵐ p : Spatial ∂(volume : Measure Spatial), p ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae h0] with p hp
    have hpos := shell_frequency_pos_of_ne_zero m hp
    have hB : 0 ≤ B := by unfold B; positivity
    have eq : w p = B*(shellFrequency m p)⁻¹ := by
      dsimp [w,B]
      rw [←mul_assoc,mul_inv]
    rw [Real.norm_eq_abs,eq,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.mpr hp) (norm_le_shell_frequency m p)) hB
  have hw0 (p) : 0 ≤ w p := by
    have hn : 0 ≤ shellFrequency m p := Real.sqrt_nonneg _
    unfold w
    positivity
  rw [positiveShellMeasure,Measure.map_apply (d.physical_shell_point_continuous m).measurable hs.measurableSet]
  refine lt_of_le_of_lt (measure_mono h) ?_
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall hw0)).mpr hi |>.lt_top

def Plane.cutMeasure (d : Plane E) (ε : Evolution) (m : ℝ) :=
  Measure.map (cutArrow ε) (d.positiveShellMeasure m)

theorem Plane.cut_locally_finite (d : Plane E) (ε : Evolution) (m : ℝ) :
    IsFiniteMeasureOnCompacts (d.cutMeasure ε m) := by
  letI := d.positive_locally_finite m
  constructor
  intro s hs
  rw [cutMeasure,Measure.map_apply (cut_arrow_continuous ε).measurable hs.measurableSet]
  have h : cutArrow ε ⁻¹' s = cutArrow ε '' s := by
    have hε (q) : cutArrow ε (cutArrow ε q) = q := by
      rcases cut_arrow_is_identity_or_negation ε with h | h
      · simp [h]
      simp [h]
    ext q
    exact ⟨fun hq => ⟨_,hq,hε q⟩,by rintro ⟨w,hw,rfl⟩; exact show cutArrow ε (cutArrow ε w) ∈ s by rwa [hε]⟩
  rw [h]
  exact (hs.image (cut_arrow_continuous ε)).measure_lt_top

end UV.SectorPlane
