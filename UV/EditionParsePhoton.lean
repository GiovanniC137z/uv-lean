import UV.ContinueNormalMaxwellModes
import UV.ContinueWilsonPhotonSewing
import UV.ContinueThinCurrentSmearing

/-! The same-clock spatial preparation on a single Euclidean readout
plane. The zero coordinate is the axial geo-momentum component.
The spatial readout ignores that coordinate at both incidences. -/
noncomputable section
namespace UV.EditionParse
open MeasureTheory Set UV.SectorPlane Filter

def spatialPart : OSFourSpace →ₗ[ℝ] Spatial where
  toFun := fun p => WithLp.toLp 2 (fun j : Fin 3 => p j.succ)
  map_add' := by intro p q; ext i; rfl
  map_smul' := by intro a p; ext i; rfl

theorem spatial_part (ω : ℝ) (k : Spatial) : spatialPart (thinSpatialPoint ω k) = k := by
  ext i
  simp [spatialPart,thinSpatialPoint]

variable {ι : Type*} [Fintype ι] (T : Spatial →ₗᵢ[ℝ] WilsonBallSpace ι) (L : ℝ)

def sameClock : OSFourSpace →L[ℝ] WilsonBallSpace ι :=
  (T.toLinearMap.comp spatialPart).toContinuousLinearMap

theorem rank_three : 3 ≤ Module.finrank ℝ (LinearMap.range (sameClock T).toLinearMap) := by
  have hs : Function.Surjective spatialPart := fun k => ⟨_,spatial_part 0 k⟩
  change 3 ≤ Module.finrank ℝ (LinearMap.range (T.toLinearMap.comp spatialPart))
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    LinearMap.finrank_range_of_inj T.injective,finrank_euclideanSpace_fin]

def envelope (p : OSFourSpace) :=
  ‖normalPhotonForm L (sameClock T) p‖^2 * min 1 ‖p‖ ^ 2 / ‖p‖ ^ 2

theorem same_clock_form (ω : ℝ) (k : Spatial) :
    normalPhotonForm L (sameClock T) (thinSpatialPoint ω k) =
    normalShellCharacteristic (L • T k) := by
  change normalShellCharacteristic (L • T (spatialPart (thinSpatialPoint ω k))) = _
  rw [spatial_part]

theorem envelope_bounded (p : OSFourSpace) : envelope T L p ≤ 1 := by
  by_cases hp : p = 0
  · simp [envelope,hp]
  unfold envelope
  rw [div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hp))]
  apply (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (normal_shell_characteristic_le_one (L • sameClock T p)))).trans
  exact pow_le_pow_left₀ (le_min zero_le_one (norm_nonneg _)) (min_le_right _ _) _

theorem envelope_integrable (hL : 0 < L) : Integrable (envelope T L) := by
  have hc := normal_photon_form_continuous L (sameClock T)
  apply (normal_continuum_maxwell_integrable hL (sameClock T) (rank_three T)).mono'
  · apply Measurable.aestronglyMeasurable; unfold envelope; fun_prop
  · filter_upwards with p
    unfold envelope wilsonPhotonDensity
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (le_min zero_le_one (norm_nonneg _)) (min_le_left _ _))) (sq_nonneg _)

def budget (d : ℕ → OSFourSpace) (N : ℕ) :=
  wilsonPerimeter d N * (1+wilsonPerimeter d N)

theorem closed_soft (d : ℕ → OSFourSpace) (N : ℕ)
    (hd : wilsonPolygonStart d N = 0) (p : OSFourSpace) :
    ‖wilsonPolygonCurrent d N p‖ ≤ budget d N * min 1 ‖p‖ := by
  have ht : 0 ≤ wilsonPerimeter d N := by unfold wilsonPerimeter; positivity
  unfold budget
  rcases le_total 1 ‖p‖ with h|h
  · rw [min_eq_left h,mul_one]
    exact (wilson_polygon_perimeter_bound _ _ _).trans (by nlinarith)
  · rw [min_eq_right h]
    exact (wilson_polygon_soft_bound d N p hd).trans
      (by nlinarith [mul_nonneg ht (norm_nonneg p)])

theorem closed_photon_bound (d e : ℕ → OSFourSpace) (N M : ℕ)
    (hd : wilsonPolygonStart d N = 0) (he : wilsonPolygonStart e M = 0) (p : OSFourSpace) :
    ‖wilsonSewnPhoton (normalPhotonForm L (sameClock T)) d e N M p‖ ≤
      budget d N * budget e M * envelope T L p := by
  rw [wilsonSewnPhoton,wilson_transverse_projection d N hd,norm_div,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
  have b := (norm_inner_le_norm (𝕜:=ℂ) (wilsonPolygonCurrent e M p)
    (wilsonPolygonCurrent d N p)).trans (mul_le_mul (closed_soft e M he p)
      (closed_soft d N hd p) (norm_nonneg _) ((norm_nonneg _).trans (closed_soft e M he p)))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg _)) (sq_nonneg _)).trans_eq
  unfold envelope
  ring


theorem closed_photon_integrable (hL : 0 < L) (d e : ℕ → OSFourSpace) (N M : ℕ)
    (hd : wilsonPolygonStart d N = 0) (he : wilsonPolygonStart e M = 0) :
    Integrable (wilsonSewnPhoton (normalPhotonForm L (sameClock T)) d e N M) := by
  apply ((envelope_integrable T L hL).const_mul (budget d N * budget e M)).mono' _
    (Eventually.of_forall (closed_photon_bound T L d e N M hd he))
  change AEStronglyMeasurable (fun p => wilsonSewnPhoton _ _ _ _ _ p) volume
  simp only [wilsonSewnPhoton,wilson_transverse_projection d N hd]
  apply Measurable.aestronglyMeasurable
  exact ((Complex.continuous_ofReal.comp
    ((normal_photon_form_continuous L (sameClock T)).norm.pow 2)).measurable.mul
      ((wilson_polygon_continuous e M).inner (𝕜 := ℂ) (wilson_polygon_continuous d N)).measurable).div
      (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).measurable

end UV.EditionParse
